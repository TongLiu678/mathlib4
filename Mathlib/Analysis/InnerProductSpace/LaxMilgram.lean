/-
Copyright (c) 2022 Daniel Roca González. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Roca González
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Lax-Milgram Theorem

We consider a Hilbert space `V` over `ℝ`
equipped with a bounded bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`.

Recall that a bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` is _coercive_
iff `∃ C, (0 < C) ∧ ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u`.
Under the hypothesis that `B` is coercive we prove the Lax-Milgram theorem:
that is, the map `InnerProductSpace.continuousLinearMapOfBilin` from
`Analysis.InnerProductSpace.Dual` can be upgraded to a continuous equivalence
`IsCoercive.continuousLinearEquivOfBilin : V ≃L[ℝ] V`.

## References

* We follow the notes of Peter Howard's Spring 2020 _M612: Partial Differential Equations_ lecture,
  see[howard]

## Tags

dual, Lax-Milgram
-/

@[expose] public section

noncomputable section

open RCLike LinearMap ContinuousLinearMap InnerProductSpace

open LinearMap (ker range)

open NNReal

universe u

namespace IsCoercive

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {B : V →L[ℝ] V →L[ℝ] ℝ}

local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

theorem bounded_below (coercive : IsCoercive B) : ∃ C, 0 < C ∧ ∀ v, C * ‖v‖ ≤ ‖B♯ v‖ := by
  rcases coercive with ⟨C, C_ge_0, coercivity⟩
  refine ⟨C, C_ge_0, ?_⟩
  intro v
  by_cases h : 0 < ‖v‖
  · refine (mul_le_mul_iff_left₀ h).mp ?_
    calc
      C * ‖v‖ * ‖v‖ ≤ B v v := coercivity v
      _ = ⟪B♯ v, v⟫_ℝ := (continuousLinearMapOfBilin_apply B v v).symm
      _ ≤ ‖B♯ v‖ * ‖v‖ := real_inner_le_norm (B♯ v) v
  · have : v = 0 := by simpa using h
    simp [this]

theorem antilipschitz (coercive : IsCoercive B) : ∃ C : ℝ≥0, 0 < C ∧ AntilipschitzWith C B♯ := by
  rcases coercive.bounded_below with ⟨C, C_pos, below_bound⟩
  refine ⟨C⁻¹.toNNReal, Real.toNNReal_pos.mpr (inv_pos.mpr C_pos), ?_⟩
  refine ContinuousLinearMap.antilipschitz_of_bound B♯ ?_
  simp_rw [Real.coe_toNNReal', max_eq_left_of_lt (inv_pos.mpr C_pos), ←
    inv_mul_le_iff₀ (inv_pos.mpr C_pos)]
  simpa using below_bound

theorem ker_eq_bot (coercive : IsCoercive B) : B♯.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  rcases coercive.antilipschitz with ⟨_, _, antilipschitz⟩
  exact antilipschitz.injective

theorem isClosed_range (coercive : IsCoercive B) : IsClosed (B♯.range : Set V) := by
  rcases coercive.antilipschitz with ⟨_, _, antilipschitz⟩
  exact antilipschitz.isClosed_range B♯.uniformContinuous

theorem range_eq_top (coercive : IsCoercive B) : B♯.range = ⊤ := by
  have := coercive.isClosed_range.completeSpace_coe
  rw [← B♯.range.orthogonal_orthogonal]
  rw [Submodule.eq_top_iff']
  intro v w mem_w_orthogonal
  rcases coercive with ⟨C, C_pos, coercivity⟩
  obtain rfl : w = 0 := by
    rw [← norm_eq_zero, ← mul_self_eq_zero, ← mul_right_inj' C_pos.ne', mul_zero, ←
      mul_assoc]
    apply le_antisymm
    · calc
        C * ‖w‖ * ‖w‖ ≤ B w w := coercivity w
        _ = ⟪B♯ w, w⟫_ℝ := (continuousLinearMapOfBilin_apply B w w).symm
        _ = 0 := mem_w_orthogonal _ ⟨w, rfl⟩
    · positivity
  exact inner_zero_left _

/-- The Lax-Milgram equivalence of a coercive bounded bilinear operator:
for all `v : V`, `continuousLinearEquivOfBilin B v` is the unique element `V`
such that `continuousLinearEquivOfBilin B v, w⟫ = B v w`.
The Lax-Milgram theorem states that this is a continuous equivalence.
-/
def continuousLinearEquivOfBilin (coercive : IsCoercive B) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofBijective B♯ coercive.ker_eq_bot coercive.range_eq_top

@[simp]
theorem continuousLinearEquivOfBilin_apply (coercive : IsCoercive B) (v w : V) :
    ⟪coercive.continuousLinearEquivOfBilin v, w⟫_ℝ = B v w :=
  continuousLinearMapOfBilin_apply B v w

theorem unique_continuousLinearEquivOfBilin (coercive : IsCoercive B) {v f : V}
    (is_lax_milgram : ∀ w, ⟪f, w⟫_ℝ = B v w) : f = coercive.continuousLinearEquivOfBilin v :=
  unique_continuousLinearMapOfBilin B is_lax_milgram

end IsCoercive

/-- Real-part coercivity for a bounded sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜`
over `𝕜 = ℝ` or `𝕜 = ℂ`. -/
def IsReCoercive {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : V, C * ‖u‖ * ‖u‖ ≤ RCLike.re (B u u)

namespace IsReCoercive

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := 𝕜)

/-- A real-part coercive sesquilinear form bounds its Riesz operator below. -/
theorem bounded_below (coercive : IsReCoercive B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : V, C * ‖v‖ ≤ ‖B♯ v‖ := by
  rcases coercive with ⟨C, hC, coercivity⟩
  refine ⟨C, hC, ?_⟩
  intro v
  by_cases hv : 0 < ‖v‖
  · refine (mul_le_mul_iff_left₀ hv).mp ?_
    calc
      C * ‖v‖ * ‖v‖ ≤ RCLike.re (B v v) := coercivity v
      _ = RCLike.re (inner 𝕜 (B♯ v) v) := by
        rw [continuousLinearMapOfBilin_apply]
      _ ≤ ‖B♯ v‖ * ‖v‖ := re_inner_le_norm (B♯ v) v
  · have : v = 0 := by simpa using hv
    simp [this]

/-- Under real-part coercivity, the associated operator is antilipschitz. -/
theorem antilipschitz (coercive : IsReCoercive B) :
    ∃ C : ℝ≥0, 0 < C ∧ AntilipschitzWith C B♯ := by
  rcases coercive.bounded_below with ⟨C, C_pos, below_bound⟩
  refine ⟨C⁻¹.toNNReal, Real.toNNReal_pos.mpr (inv_pos.mpr C_pos), ?_⟩
  refine ContinuousLinearMap.antilipschitz_of_bound B♯ ?_
  simp_rw [Real.coe_toNNReal', max_eq_left_of_lt (inv_pos.mpr C_pos),
    ← inv_mul_le_iff₀ (inv_pos.mpr C_pos)]
  simpa using below_bound

/-- The homogeneous variational problem has trivial kernel. -/
theorem ker_eq_bot (coercive : IsReCoercive B) : B♯.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  rcases coercive.antilipschitz with ⟨_, _, antilipschitz⟩
  exact antilipschitz.injective

/-- The range of the associated operator is closed. -/
theorem isClosed_range (coercive : IsReCoercive B) :
    IsClosed (B♯.range : Set V) := by
  rcases coercive.antilipschitz with ⟨_, _, antilipschitz⟩
  exact antilipschitz.isClosed_range B♯.uniformContinuous

/-- The associated operator is surjective onto the Hilbert space. -/
theorem range_eq_top (coercive : IsReCoercive B) : B♯.range = ⊤ := by
  have := coercive.isClosed_range.completeSpace_coe
  rw [← B♯.range.orthogonal_orthogonal]
  rw [Submodule.eq_top_iff']
  intro v w mem_w_orthogonal
  rcases coercive with ⟨C, C_pos, coercivity⟩
  obtain rfl : w = 0 := by
    rw [← norm_eq_zero, ← mul_self_eq_zero, ← mul_right_inj' C_pos.ne', mul_zero,
      ← mul_assoc]
    apply le_antisymm
    · calc
        C * ‖w‖ * ‖w‖ ≤ RCLike.re (B w w) := coercivity w
        _ = RCLike.re (inner 𝕜 (B♯ w) w) := by
          rw [continuousLinearMapOfBilin_apply]
        _ = 0 := by
          have horth : inner 𝕜 (B♯ w) w = 0 := mem_w_orthogonal _ ⟨w, rfl⟩
          simp [horth]
    · positivity
  exact inner_zero_left _

/-- The `RCLike` Lax-Milgram continuous linear equivalence induced by a real-part
coercive, bounded sesquilinear form. -/
def continuousLinearEquivOfBilin (coercive : IsReCoercive B) : V ≃L[𝕜] V :=
  ContinuousLinearEquiv.ofBijective B♯ coercive.ker_eq_bot coercive.range_eq_top

@[simp]
theorem continuousLinearEquivOfBilin_apply (coercive : IsReCoercive B) (v w : V) :
    inner 𝕜 (coercive.continuousLinearEquivOfBilin v) w = B v w :=
  continuousLinearMapOfBilin_apply B v w

theorem unique_continuousLinearEquivOfBilin (coercive : IsReCoercive B) {v f : V}
    (h : ∀ w, inner 𝕜 f w = B v w) : f = coercive.continuousLinearEquivOfBilin v :=
  unique_continuousLinearMapOfBilin B h

/-- Energy stability estimate for the Lax-Milgram inverse. -/
theorem norm_symm_le (coercive : IsReCoercive B) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : V, C * ‖coercive.continuousLinearEquivOfBilin.symm f‖ ≤ ‖f‖ := by
  rcases coercive.bounded_below with ⟨C, hC, hbelow⟩
  refine ⟨C, hC, fun f => ?_⟩
  have happly : B♯ (coercive.continuousLinearEquivOfBilin.symm f) = f :=
    coercive.continuousLinearEquivOfBilin.apply_symm_apply f
  calc
    C * ‖coercive.continuousLinearEquivOfBilin.symm f‖
        ≤ ‖B♯ (coercive.continuousLinearEquivOfBilin.symm f)‖ := hbelow _
    _ = ‖f‖ := congrArg norm happly

end IsReCoercive
