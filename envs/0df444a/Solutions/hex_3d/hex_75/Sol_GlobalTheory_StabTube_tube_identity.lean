-- Prove2me | solution 1 for GlobalTheory.StabTube.tube_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:21.412338+00:00
-- url     : https://prove2.me/submissions/29c3ba0f-2620-4fb1-93e8-e96ddab3f090

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
import Theorems.hex_da.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x1_lmulM_cont
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_b1.hex_2a.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_lmulM_cont
import Theorems.hex_76.hex_28.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_lmulM_cont
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_eb.hex_45.Thm_PI_RhsWLim_W_HU_lmulM_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
open GlobalTheory GlobalTheory.StabTube
variable {k r : ℕ}
namespace GlobalTheory.StabTube
theorem _root_.solution (G K : Set (Mat k r)) (μ ν : Measure (Mt k r)) [SFinite μ] [SFinite ν]
    (hμ : μ {x | Matrix.of x ∉ G} = 0) (hν : ν {x | Matrix.of x ∉ K} = 0)
    (hR : ∀ p ∈ K, μ.map (rmulM p) = μ) (hL : ∀ s ∈ K, ν.map (lmulM s) = ν)
    {T B S : Set (Mt k r)} (hT : MeasurableSet T) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (h1 : ∀ g : Mt k r, Matrix.of g ∈ G → g ∈ T → ∃ h0 ∈ K, ∀ h : Mt k r, Matrix.of h ∈ K →
      (lmulM (Matrix.of g) h ∈ B ↔ lmulM h0 h ∈ S))
    (h2 : ∀ g : Mt k r, Matrix.of g ∈ G → g ∉ T → ∀ h : Mt k r, Matrix.of h ∈ K → lmulM (Matrix.of g) h ∉ B) :
    ν Set.univ * μ B = ν S * μ T := by
  have hc : Continuous fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2 :=
    Continuous.matrix_mul (A := fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r))
      (B := fun p : Mt k r × Mt k r => (Matrix.of p.2 : Mat k r)) continuous_fst continuous_snd
  have hD : MeasurableSet ((fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2) ⁻¹' B) := hc.measurable hB
  have e1 := Measure.prod_apply (μ := μ) (ν := ν) hD
  have e2 := Measure.prod_apply_symm (μ := μ) (ν := ν) hD
  have aμ : ∀ᵐ g ∂μ, Matrix.of g ∈ G := hμ
  have aν : ∀ᵐ h ∂ν, Matrix.of h ∈ K := hν
  rw [← lintegral_indicator_const hT, mul_comm, ← lintegral_const]
  refine Eq.trans (lintegral_congr_ae ?_) ((e2.symm.trans e1).trans (lintegral_congr_ae ?_))
  · filter_upwards [aν] with h hh
    have hm : Measurable (rmulM (Matrix.of h) : Mt k r → Mt k r) :=
      (hc.comp (continuous_id.prodMk continuous_const)).measurable
    conv_lhs => rw [← hR _ hh, Measure.map_apply hm hB]
    rfl
  · filter_upwards [aμ] with g hg
    by_cases hgT : g ∈ T
    · obtain ⟨h0, hh0, H⟩ := h1 g hg hgT
      rw [Set.indicator_of_mem hgT]
      conv_rhs => rw [← hL _ hh0, Measure.map_apply (HU.lmulM_cont h0).measurable hS]
      refine measure_congr ?_
      filter_upwards [aν] with h hh
      exact propext (H h hh)
    · rw [Set.indicator_of_notMem hgT]
      refine measure_mono_null (fun h hh => ?_) hν
      exact fun hK => h2 g hg hgT h hK hh
end GlobalTheory.StabTube
