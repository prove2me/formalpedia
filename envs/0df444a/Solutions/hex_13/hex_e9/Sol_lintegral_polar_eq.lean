-- Prove2me | solution 1 for lintegral_polar_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:28.877196+00:00
-- url     : https://prove2.me/submissions/730f3961-2191-48a9-8c88-5c4f2e89b01f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_25.hex_76.Thm_polarCoord_symm_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, F (ρ * cexp (θ * I)) =
      ∫⁻ z, F z := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  simp_rw [polarCoord_symm_eq]
  rw [setLIntegral_prod]
  · refine lintegral_congr fun ρ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  · exact (measurable_fst.ennreal_ofReal.smul (hF.comp (by fun_prop))).aemeasurable
