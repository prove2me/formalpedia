-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:37.923902+00:00
-- url     : https://prove2.me/submissions/7bff85f1-3685-49f7-ab9a-041426d2df41

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_aa.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_source_eq_d8b563c83487
import Theorems.hex_f7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_target_eq_0b3a7f46e824
import Theorems.hex_f0.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_lintegral_dens_trans_90673e070f16
import Theorems.hex_b9.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_jacC_trans_continuousOn_9b18fb357c4b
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (dV : SmoothVolume A) (j k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    dV.dens j y = Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det *
      dV.dens k (((A.chart j).symm.trans (A.chart k)) y) := by
  set T := (A.chart j).symm.trans (A.chart k) with hT
  have hU := T.open_source
  have hsub : T.source ⊆ (A.chart j).target := trans_source_eq (A := A) j k ▸ inter_subset_left
  have hc1 : ContinuousOn (dV.dens j) T.source := (dV.smooth j).continuousOn.mono hsub
  have hc2 : ContinuousOn (fun y => Complex.normSq (jacC T y).det * dV.dens k (T y)) T.source := by
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_normSq.comp_continuousOn
        ((continuous_id.matrix_det).comp_continuousOn (jacC_trans_continuousOn j k))
    · refine (dV.smooth k).continuousOn.comp T.continuousOn fun z hz => ?_
      have := T.map_source hz
      rw [trans_target_eq] at this
      exact this.1
  have hae : (fun y => ENNReal.ofReal (dV.dens j y)) =ᵐ[volume.restrict T.source]
      fun y => ENNReal.ofReal (Complex.normSq (jacC T y).det * dV.dens k (T y)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (ENNReal.measurable_ofReal.comp_aemeasurable (hc1.aemeasurable hU.measurableSet))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hc2.aemeasurable hU.measurableSet))
      fun s hs _ => ?_
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    have h := lintegral_dens_trans dV j k (s.indicator 1) (measurable_one.indicator hs)
    have e1 : (fun z => s.indicator (fun y => ENNReal.ofReal (dV.dens j y)) z) =
        fun z => s.indicator 1 z * ENNReal.ofReal (dV.dens j z) := by
      funext z; by_cases hz : z ∈ s <;> simp [hz]
    have e2 : (fun z => s.indicator
        (fun y => ENNReal.ofReal (Complex.normSq (jacC T y).det * dV.dens k (T y))) z) =
        fun z => ENNReal.ofReal (Complex.normSq (jacC T z).det) *
          (s.indicator 1 z * ENNReal.ofReal (dV.dens k (T z))) := by
      funext z
      by_cases hz : z ∈ s <;> simp [hz, ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    rw [e1, e2]
    exact h
  have hcont1 : ContinuousOn (fun y => ENNReal.ofReal (dV.dens j y)) T.source :=
    ENNReal.continuous_ofReal.comp_continuousOn hc1
  have hcont2 : ContinuousOn
      (fun y => ENNReal.ofReal (Complex.normSq (jacC T y).det * dV.dens k (T y))) T.source :=
    ENNReal.continuous_ofReal.comp_continuousOn hc2
  have heq := Measure.eqOn_open_of_ae_eq hae hU hcont1 hcont2 hy
  have hp1 : 0 ≤ dV.dens j y := (dV.pos j y (hsub hy)).le
  have hp2 : 0 ≤ Complex.normSq (jacC T y).det * dV.dens k (T y) := by
    have := T.map_source hy
    rw [trans_target_eq] at this
    exact mul_nonneg (Complex.normSq_nonneg _) (dV.pos k _ this.1).le
  exact (ENNReal.ofReal_eq_ofReal_iff hp1 hp2).1 heq
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
