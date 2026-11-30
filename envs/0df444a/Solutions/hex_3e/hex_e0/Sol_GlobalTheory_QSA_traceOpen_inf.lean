-- Prove2me | solution 1 for GlobalTheory.QSA.traceOpen_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:44.798608+00:00
-- url     : https://prove2.me/submissions/56d033da-9993-4e01-b472-fa237e6319a6

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_0d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOpen
import Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneReOpenNearOfIsUnitStatement
import Definitions.hex_ed.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuaternionNormOneNearReSqNeOneStatement
import Definitions.hex_f3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZeroStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenProdStatement
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenPiStatement
import Definitions.hex_a3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenFiniteAdeleRingStatement
import Definitions.hex_83.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsQuaternionNormOneReEqStatement
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePlaceCompletionNhdsNEZeroNeBotStatement
import Definitions.hex_8a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneAdicCompletionNumberFieldStatement
import Definitions.hex_15.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenAdeles
import Theorems.hex_70.hex_98.Thm_GlobalTheory_QSA_traceOpen_field
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_9f.Thm_GlobalTheory_T_infinitePlace_completion_nhdsNE_zero_neBot
import Theorems.hex_b2.hex_81.Thm_GlobalTheory_T_quaternionNormOneTraceOpen_pi
import Theorems.hex_5f.hex_ea.Thm_GlobalTheory_T_squaringOpenAtOne_of_complete_two_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA
namespace GlobalTheory.QSA
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a b : F) (ha : a ≠ 0) :
    TraceOpen (InfiniteAdeleRing F) (algebraMap F (InfiniteAdeleRing F) a) (algebraMap F (InfiniteAdeleRing F) b) := by
  refine GlobalTheory.T.quaternionNormOneTraceOpen_pi (InfinitePlace F) (fun w => w.Completion) _ _ (fun w => ?_)
  have h2 : (2 : w.Completion) ≠ 0 := by
    have := (map_ne_zero (algebraMap F w.Completion)).2 (two_ne_zero : (2 : F) ≠ 0)
    rwa [map_ofNat] at this
  exact traceOpen_field _ h2 (GlobalTheory.T.infinitePlace_completion_nhdsNE_zero_neBot F w) (GlobalTheory.T.squaringOpenAtOne_of_complete_two_ne_zero _ h2) _ _ ((map_ne_zero (algebraMap F w.Completion)).2 ha)
end GlobalTheory.QSA
