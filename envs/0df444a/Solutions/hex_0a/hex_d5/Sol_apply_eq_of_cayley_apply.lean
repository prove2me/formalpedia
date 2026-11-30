-- Prove2me | solution 1 for apply_eq_of_cayley_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:57.204018+00:00
-- url     : https://prove2.me/submissions/e47500d6-9409-4ceb-a935-ca823ac06898

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c4.hex_c4.Thm_cayley_mul_sub
public import Theorems.hex_80.hex_33.Thm_add_I_mul_exp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]
theorem _root_.solution (hW : IsUnit (1 - W)) {x : E} {ν : ℝ}
    (hx : cayley W x = (ν : ℂ) • x) :
    W x = exp (((2 * Real.arctan ν - Real.pi : ℝ) : ℂ) * I) • x := by
  have h := congrArg (fun T : E →L[ℂ] E => T x) (cayley_mul_sub hW)
  simp only [ContinuousLinearMap.mul_apply, hx, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply] at h
  -- `ν (x - W x) = i (x + W x)`, so `(ν + i) W x = (ν - i) x`
  have hνI : (ν : ℂ) + I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  have key : ((ν : ℂ) + I) • W x = ((ν : ℂ) - I) • x := by
    rw [smul_sub, smul_add] at h
    rw [add_smul, sub_smul]
    linear_combination (norm := module) -h
  have e := add_I_mul_exp ν
  set c := exp (((2 * Real.arctan ν - Real.pi : ℝ) : ℂ) * I)
  calc W x = ((ν : ℂ) + I)⁻¹ • (((ν : ℂ) + I) • W x) := by
        rw [smul_smul, inv_mul_cancel₀ hνI, one_smul]
    _ = ((ν : ℂ) + I)⁻¹ • (((ν : ℂ) + I) * c) • x := by rw [key, e]
    _ = c • x := by rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hνI, one_mul]
