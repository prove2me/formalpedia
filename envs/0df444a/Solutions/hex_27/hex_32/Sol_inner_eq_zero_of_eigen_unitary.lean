-- Prove2me | solution 1 for inner_eq_zero_of_eigen_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:46.398131+00:00
-- url     : https://prove2.me/submissions/7de066c5-8cd5-46fa-830f-a21615e921f0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    {a c : ℂ} (ha : ‖a‖ = 1) (hac : a ≠ c) {x y : E} (hx : U x = a • x) (hy : U y = c • y) :
    ⟪x, y⟫_ℂ = 0 := by
  have h1 : ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.star_eq_adjoint, Unitary.star_mul_self_of_mem hU,
      ContinuousLinearMap.one_apply]
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have hca : (starRingEnd ℂ) a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have h2 : ((starRingEnd ℂ) a * c - 1) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    apply hac
    have : (starRingEnd ℂ) a * c = (starRingEnd ℂ) a * a := by rw [hca]; exact sub_eq_zero.1 h
    have hne : (starRingEnd ℂ) a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hca; exact zero_ne_one hca
    exact (mul_left_cancel₀ hne this).symm
  · exact h
