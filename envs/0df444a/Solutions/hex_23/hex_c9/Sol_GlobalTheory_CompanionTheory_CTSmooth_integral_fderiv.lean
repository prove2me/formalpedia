-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTSmooth.integral_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:56.741613+00:00
-- url     : https://prove2.me/submissions/ffa81b01-1082-4235-8dec-d060e7f837dd

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Theorems.hex_2a.hex_ee.Thm_GlobalTheory_CompanionTheory_CTSmooth_lo_lie
import Theorems.hex_b8.hex_e4.Thm_GlobalTheory_CompanionTheory_CTSmooth_integrable_chart
import Theorems.hex_99.hex_45.Thm_GlobalTheory_CompanionTheory_CTSmooth_fderiv_fun
import Theorems.hex_f1.hex_92.Thm_GlobalTheory_CuspRep_JointCont_chart_mul_finGL_of_fix
import Theorems.hex_ba.hex_81.Thm_GlobalTheory_CuspRep_JointCont_continuous_finPart
import Theorems.hex_07.hex_31.Thm_GlobalTheory_CuspRep_JointCont_continuous_infPart
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_CuspRep_JointCont_unip_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Topology Filter Metric
open GlobalTheory.CuspRep.JointCont (finPart infPart unip_mul_eq continuous_infPart continuous_finPart chart_mul_finGL_of_fix)
open GlobalTheory.ThetaPull (invL invL_smooth)
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
variable [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)]
  (ν : Measure (BlockIx a r → Ad E)) [IsFiniteMeasure ν]
namespace GlobalTheory.CompanionTheory.CTSmooth
theorem _root_.solution {φ : Sm E a} (hφ : LO φ) (g : GA E a) {y : Lie E a} (hy : y ∈ invSet E a) :
    ∫ x : BlockIx a r → Ad E, fderiv ℝ (chart φ.1 (unip x * g)) y ∂ν = ∑ i : Ix E a,
      ContinuousLinearMap.smulRightL ℝ (Lie E a) ℂ (coordL i (invL y)) (ct ν (lie E a (bs E a i) φ) g y) := by
  rw [fderiv_fun φ g hy, integral_finset_sum _ fun i _ =>
    ContinuousLinearMap.integrable_comp _ (integrable_chart ν (lo_lie hφ _) g hy)]
  exact Finset.sum_congr rfl fun i _ =>
    ContinuousLinearMap.integral_comp_comm _ (integrable_chart ν (lo_lie hφ _) g hy)
end GlobalTheory.CompanionTheory.CTSmooth
