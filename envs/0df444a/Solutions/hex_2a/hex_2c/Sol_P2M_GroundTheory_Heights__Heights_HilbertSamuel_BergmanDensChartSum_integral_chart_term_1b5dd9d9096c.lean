-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_integral_chart_term_1b5dd9d9096c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:55.446921+00:00
-- url     : https://prove2.me/submissions/2ea75096-a688-488d-a8f0-be8f3d385af1

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_f5.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_continuous_ca700b804172
import Theorems.hex_15.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_continuous_of_smooth_ec061e6e58ad
import Theorems.hex_16.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_restrict_source_eq_64b554d6c0f1
import Theorems.hex_48.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) (P : ChartPartition A)
    (g : X → ℝ) (hg : Continuous g) (j : Fin A.n) :
    ∫ x, P.χ j x * g x * bergmanDens W dV x ∂dV.μ =
      (∫ y in (A.chart j).target, P.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) *
        chernTopDens W j y) / (D.factorial : ℝ) := by
  have hFc : Continuous fun x => P.χ j x * g x * bergmanDens W dV x :=
    ((continuous_of_smooth (P.smooth j)).mul hg).mul (bergmanDens_continuous W dV)
  have hT : MeasurableSet (A.chart j).target := (A.chart j).open_target.measurableSet
  have hsymm : AEMeasurable (A.chart j).symm (volume.restrict (A.chart j).target) :=
    (A.chart j).continuousOn_symm.aemeasurable hT
  have hsymm' : AEMeasurable (A.chart j).symm ((volume.restrict (A.chart j).target).withDensity
      fun y => ENNReal.ofReal (dV.dens j y)) :=
    hsymm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hd : AEMeasurable (fun y => ENNReal.ofReal (dV.dens j y))
      (volume.restrict (A.chart j).target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((dV.smooth j).continuousOn.aemeasurable hT)
  have hzero : ∀ x ∉ (A.chart j).source, P.χ j x * g x * bergmanDens W dV x = 0 := by
    intro x hx
    have h0 : P.χ j x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (P.tsupport_subset j h)
    simp [h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, restrict_source_eq dV j,
    integral_map hsymm' hFc.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  refine setIntegral_congr_fun hT fun y hy => ?_
  have hpos := dV.pos j y hy
  have hfac : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos D).ne'
  simp only [bergmanDens_symm W dV j hy, smul_eq_mul, ENNReal.toReal_ofReal hpos.le]
  field_simp
  try ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
