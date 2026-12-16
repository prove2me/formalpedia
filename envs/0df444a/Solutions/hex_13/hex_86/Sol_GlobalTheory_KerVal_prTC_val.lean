-- Prove2me | solution 1 for GlobalTheory.KerVal.prTC_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:15.547485+00:00
-- url     : https://prove2.me/submissions/6ace1fb4-ac4a-40a0-ae26-6fc6fc827359

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TargetPairingSizesInCoefficientFieldValueGroup
import Theorems.hex_d9.hex_6e.Thm_GlobalTheory_KerVal_onMin_canInv_mem
import Theorems.hex_74.hex_5f.Thm_GlobalTheory_KerVal_colLen_le_of_fits
import Theorems.hex_00.hex_3a.Thm_GlobalTheory_KerVal_tgtFun_rat
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a8.hex_c3.Thm_GlobalTheory_T_toy_entPl_canOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KerVal
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l) (Y : DivX (I.rec7 l Z)) (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (Pl : Examples₂.EntPl (I.rec7 l Z)) (Bs : PlaceMatrixFamily (I.rec7 l Z)), I.QpIs Y.Qp → I.StdO l Z Y.Qp O → BasOk Pl O Bs → (∀ u a w, LevFree Y u a w → ∀ i, i ≤ B.R.m → ∀ c τ j k, ∃ x : (I.rec7 l Z).what₂.LL, Bs u a w i c τ j k = Pl.iL w x) → (∀ u a i, i < B.R.m → UnfIsAll (O u a) i) → ColIn.JetsIn I → ∀ u μ w, LevFree Y u μ w → ∀ i, i < (I.rec7 l Z).R.m → ∀ (c' : ((I.rec7 l Z).chTw u μ).cls (i + 1)) (v' : ValQ O u μ (i + 1)) (J : KM.ColChoice ((I.rec7 l Z).R.N (i + 1)) (nuD (I.rec7 l Z) u i)), ∃ b : (I.rec7 l Z).what₂.LL, ‖prTC Pl O Bs u μ w i c' v' J‖ = ‖Pl.iL w b‖ := by
  intro B X I _ _ l Z _ Y O Pl Bs _ _ _ hEnt _ _ u μ w hw i hi c' v' J
  obtain ⟨b, hb⟩ := GlobalTheory.KerVal.onMin_canInv_mem Pl w _ _
    (GlobalTheory.KerVal.colLen_le_of_fits (nuFits_tgt (I.rec7 l Z) u i hi))
    (tgtFun Pl Bs u μ w i c' (secC O u μ (i + 1) v'))
    (canT_of Pl Bs (GlobalTheory.T.toy_entPl_canOnto _ Pl) u μ w i hi c' (secC O u μ (i + 1) v'))
    (GlobalTheory.KerVal.tgtFun_rat Pl Bs u μ w i c' (hEnt u μ w hw (i + 1) hi c') (secC O u μ (i + 1) v')) J
  exact ⟨b, congrArg norm hb⟩
end GlobalTheory.KerVal
