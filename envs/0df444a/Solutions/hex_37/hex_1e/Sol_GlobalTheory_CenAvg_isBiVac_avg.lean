-- Prove2me | solution 1 for GlobalTheory.CenAvg.isBiVac_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:16.275017+00:00
-- url     : https://prove2.me/submissions/992b9453-6648-4e7d-ba88-4e3da1023e21

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_50.hex_84.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageSmoothFamilyClosedUnderDerivatives
import Definitions.hex_28.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvariStatement
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorIntegralCommOfBoundedFiniteMeasureStatement
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageThetaFamilySmoothStatement
import Definitions.hex_fd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaHeisenbergDerivStatement
import Definitions.hex_e4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOneParamDerivOrthDecJoinedEqSumStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorFirstCommutesHeisenbergDerivativeSecStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergDerivWeilTranslateContinuousCombinatioStatement
import Definitions.hex_af.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactRealPointsOfDefiniteHermitianSpaceDataStatement
import Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumNonzeroCuspForm
import Theorems.hex_44.hex_9c.Thm_GlobalTheory_CenAvg_avg_fix_left
import Theorems.hex_6b.hex_e7.Thm_GlobalTheory_CenAvg_avg_fix_right
import Theorems.hex_42.hex_5b.Thm_GlobalTheory_CenAvg_isBiTheta_avg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_73.hex_50.Thm_GlobalTheory_FrComb_nsmul_fin
import Theorems.hex_d0.hex_18.Thm_GlobalTheory_FrComb_slice_left
import Theorems.hex_34.hex_22.Thm_GlobalTheory_FrComb_slice_right
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CenAvg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {A S A' : HSp D} {χA χS χS' χA' : (AE D)ˣ →* Circle} {oma : Om A S} {omb : Om S A'}
  {K : Type} [MeasurableSpace K]
variable (μ : Measure K) {j : K → GA D A} (c : K → ℂ) {G : WO A S → WO S A' → ℂ}
variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {c}
namespace GlobalTheory.CenAvg
theorem _root_.solution (ha : IsWeilDatumO ψ A S χA χS oma) (hb : IsWeilDatumO ψ S A' χS' χA' omb) (hB : BiAct D)
    (hjc : Continuous j) (hj : ∀ k, j k ∈ GinfC A) (hc : Continuous c) (hG : IsBiTheta ψ A S A' G) {LA LS LA'}
    (hv : IsBiVac ψ A S A' LA LS LA' G) : IsBiVac ψ A S A' LA LS LA' (avg oma μ j c G) := by
  have h := isBiTheta_avg μ ha hb hB hjc hj hc hG
  refine ⟨h.cont, fun v => ⟨GlobalTheory.FrComb.slice_left h v, fun w hw => ?_, fun e he w hw hw' => ?_⟩,
    fun u => ⟨GlobalTheory.FrComb.slice_right h u, fun w hw => ?_, fun e he w hw hw' => ?_⟩⟩
  · exact avg_fix_left μ c ha hj (hv.left v).1 (GlobalTheory.FrComb.nsmul_fin (GlobalTheory.SplitScalar.latO_fin hw) 2) ((hv.left v).2.1 w hw)
  · exact avg_fix_left μ c ha hj (hv.left v).1 (GlobalTheory.SplitScalar.latO_fin hw) ((hv.left v).2.2 e he w hw hw')
  · exact avg_fix_right μ c (fun u' => (hv.right u').2.1 w hw) u
  · exact avg_fix_right μ c (fun u' => (hv.right u').2.2 e he w hw hw') u
end GlobalTheory.CenAvg
