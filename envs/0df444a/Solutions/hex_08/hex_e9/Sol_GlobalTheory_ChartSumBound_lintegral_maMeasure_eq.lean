-- Prove2me | solution 1 for GlobalTheory.ChartSumBound.lintegral_maMeasure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:17:30.177048+00:00
-- url     : https://prove2.me/submissions/30e6e2d7-b86b-41b1-87e8-b9ee6c0f0955

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_7d.hex_8c.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg_of_psh
import Theorems.hex_21.hex_25.Thm_ReciprocityTheory_AnForm_M_maMeasure_eq_sum
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.ChartSumBound
namespace GlobalTheory.ChartSumBound
theorem _root_.solution {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (B : FinHolAtlas n Y) (Ψ : LocPot Y) (hΨ : IsPotential B Ψ) (hpsh : IsPsh B Ψ)
    (hne : Nonempty (ChartPartition B)) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂maMeasure B (fun _ => Ψ) = ∑ k, ∫⁻ z in (B.chart k).target,
      ENNReal.ofReal (hne.some.χ k ((B.chart k).symm z)) *
        (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by
  rw [maMeasure_eq_sum B _ hne, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold chartMeasure
  have hTm := (B.chart k).open_target.measurableSet
  have hsm : AEMeasurable (B.chart k).symm (volume.restrict (B.chart k).target) :=
    (B.chart k).continuousOn_symm.aemeasurable hTm
  have hχc : ContinuousOn (fun y => hne.some.χ k ((B.chart k).symm y)) (B.chart k).target := by
    simpa [Function.comp_def] using (hne.some.smooth k k).continuousOn
  have hdc := locDensCont B (fun _ => Ψ) (fun _ => hΨ) k
  rw [lintegral_map' hg.aemeasurable (hsm.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀
      (f := fun y => ENNReal.ofReal (hne.some.χ k ((B.chart k).symm y) * locDens B (fun _ => Ψ) k y))
      (g := fun a => g ((B.chart k).symm a))
      ((hχc.mul hdc).aemeasurable hTm).ennreal_ofReal (hg.comp_aemeasurable hsm)]
  refine setLIntegral_congr_fun hTm fun z hz => ?_
  have h0 := locDens_nonneg_of_psh B (fun _ => Ψ) (fun _ => hΨ) (fun _ => hpsh) k hz
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [ENNReal.ofReal_mul (hne.some.nonneg k _), Real.enorm_eq_ofReal h0]
  ring
end GlobalTheory.ChartSumBound
