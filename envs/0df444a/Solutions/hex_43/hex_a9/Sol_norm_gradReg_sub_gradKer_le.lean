-- Prove2me | solution 1 for norm_gradReg_sub_gradKer_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:07.61153+00:00
-- url     : https://prove2.me/submissions/b1cabff5-36f4-4979-a2a2-5215014a71a7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2f.hex_b3.Thm_IsBesselSol_sub_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (y : ℂ) : ‖gradReg ε y - gradKer y‖ ≤ ‖y‖⁻¹ := by
  by_cases h : y = 0
  · simp [h, gradReg, gradKer]
  have hy : 0 < ‖y‖ := norm_pos_iff.2 h
  unfold gradReg gradKer
  have hsmul : (‖y‖ ^ 2 + ε ^ 2)⁻¹ • innerSL ℝ y - (‖y‖ ^ 2)⁻¹ • innerSL ℝ y =
      ((‖y‖ ^ 2 + ε ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹) • innerSL ℝ y := by
    rw [sub_smul]
  rw [hsmul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
  have h1 : 0 < (‖y‖ ^ 2)⁻¹ - (‖y‖ ^ 2 + ε ^ 2)⁻¹ + (‖y‖ ^ 2 + ε ^ 2)⁻¹ := by
    simp; positivity
  have h2 : (‖y‖ ^ 2 + ε ^ 2)⁻¹ ≤ (‖y‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ε])
  rw [abs_of_nonpos (by linarith), neg_sub]
  calc ((‖y‖ ^ 2)⁻¹ - (‖y‖ ^ 2 + ε ^ 2)⁻¹) * ‖y‖ ≤ (‖y‖ ^ 2)⁻¹ * ‖y‖ := by
        have : 0 ≤ (‖y‖ ^ 2 + ε ^ 2)⁻¹ := by positivity
        nlinarith
    _ = ‖y‖⁻¹ := by field_simp
