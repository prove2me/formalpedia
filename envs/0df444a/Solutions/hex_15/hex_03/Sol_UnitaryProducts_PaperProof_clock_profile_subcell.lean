-- Prove2me | solution 1 for UnitaryProducts.PaperProof.clock_profile_subcell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:48.397955+00:00
-- url     : https://prove2.me/submissions/657e97e9-8be4-4eac-bc4a-94c33d18d90e

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Theorems.hex_8b.hex_2a.Thm_UnitaryProducts_Paper_UnitStepsProse_ae_eq_of_eqOn_Ioo
public import Theorems.hex_8e.hex_dc.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_eq_of_abs_sub_lt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (j : ℤ) {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume (j + a) (j + b) ∧
    (∫ t in (j + a)..(j + b), f (t - clock t)) = ∫ u in a..b, f u := by
  have he : Set.EqOn (fun t ↦ f (t - (j : ℝ)))
      (fun t ↦ f (t - clock t)) (Ioo (j + a) (j + b)) := by
    intro t ht
    have hclock : clock t = j := clock_eq_of_abs_sub_lt
      (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simp only [hclock]
  have hae := ae_eq_of_eqOn_Ioo (show (j : ℝ) + a ≤ j + b by linarith) he
  have hi : IntervalIntegrable (fun t ↦ f (t - (j : ℝ))) volume (j + a) (j + b) :=
    (hf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  refine ⟨hi.congr_ae hae, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict hae.symm,
    intervalIntegral.integral_comp_sub_right]
  simp only [add_sub_cancel_left]
end UnitaryProducts.PaperProof
