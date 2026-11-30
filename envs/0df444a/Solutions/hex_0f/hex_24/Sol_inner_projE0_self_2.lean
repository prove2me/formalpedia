-- Prove2me | solution 2 for inner_projE0_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:41.061136+00:00
-- url     : https://prove2.me/submissions/638bb516-e3f3-46dc-83f1-7681763320c9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_84.hex_c1.Thm_inner_e0


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
theorem _root_.solution (x : L2N) : ⟪x, projE0 x⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
  simp only [projE0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
    inner_e0]
  rw [← inner_conj_symm, inner_e0, Complex.mul_conj']
  simp [← Complex.ofReal_pow]
