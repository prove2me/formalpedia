-- Prove2me | solution 1 for GlobalTheory.Adopt.away_from_places_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:31.867953+00:00
-- url     : https://prove2.me/submissions/ec1b9ce2-aeb7-4249-ab9d-9e2694f5457d

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayFromPlacesBound
import Theorems.hex_9b.hex_70.Thm_TwistAwayFromPlace_GlobalTheory_CompanionTheory_Twist_away_k
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
namespace _root_.GlobalTheory.Adopt
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → AwayK := by
  first | exact @TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k | exact TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k | (intros; apply TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k <;> assumption)
end _root_.GlobalTheory.Adopt
