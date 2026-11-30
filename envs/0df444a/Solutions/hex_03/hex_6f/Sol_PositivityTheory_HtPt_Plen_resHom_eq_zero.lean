-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.resHom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:55:46.377072+00:00
-- url     : https://prove2.me/submissions/1b427600-4364-4105-b5ee-6441653a5180

import Definitions.hex_b1.hex_ed.Def_GroundTheory_FunctionField_PlaceBridge
import Definitions.hex_ea.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PNoetherIntegralClosure
import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Theorems.hex_08.hex_05.Thm_GroundTheory_FunctionField_Place_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
omit [IsFunctionField k K]
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (A : Type) [CommRing A] [Algebra k A] [Algebra A K] [IsScalarTower k A K]
    (v : Place k K) (hv : ∀ a : A, algebraMap A K a ∈ v.ring) (a : A) :
    resHom A v hv a = 0 ↔ v.ring.valuation (algebraMap A K a) < 1 := by
  change residue v.ring ⟨algebraMap A K a, hv a⟩ = 0 ↔ _
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
end PositivityTheory.HtPt.Plen
