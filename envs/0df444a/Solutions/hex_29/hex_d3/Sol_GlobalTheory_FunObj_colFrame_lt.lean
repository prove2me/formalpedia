-- Prove2me | solution 1 for GlobalTheory.FunObj.colFrame_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:28.738729+00:00
-- url     : https://prove2.me/submissions/438c3169-3c3b-4635-a89b-97592ea54deb

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] borelKw
attribute [local instance] borelSpaceKw
namespace GlobalTheory.FunObj
theorem _root_.solution (L : LevCh D T) {j : ℕ} (h : j < D.R.m) : HEq (colFrame L j) (L.βY j) := by
  cases j with
  | zero => rfl
  | succ j => rw [colFrame, dif_pos h]; exact cast_heq _ _
end GlobalTheory.FunObj
