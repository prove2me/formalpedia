-- Prove2me | solution 1 for LateralTheory.E.PointEvaluationWitness.LeafPtW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:14:15.907895+00:00
-- url     : https://prove2.me/submissions/7ee749a2-6c4a-4cb5-a150-e7a94a861ecb

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
import Theorems.hex_c9.hex_01.Thm_LateralTheory_E_PointEvaluationWitness_hrelZero
import Theorems.hex_bb.hex_fe.Thm_LateralTheory_E_PointEvaluationWitness_proper_base_change_closed_fiber_strictly_henselian_equivalence_holds
import Theorems.hex_10.hex_1d.Thm_LateralTheory_E_LeafPtWPf_LeafPtW_of
import Theorems.hex_2b.hex_b4.Thm_LateralTheory_E_LeafPtWPf_closedLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PointEvaluationWitness
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling LateralTheory.E.LeafPtWPf
namespace LateralTheory.E.PointEvaluationWitness
theorem _root_.solution : LateralTheory.E.SecondDegreeKilling.LeafPtW :=
  LateralTheory.E.LeafPtWPf.LeafPtW_of hrelZero closedLift proper_base_change_closed_fiber_strictly_henselian_equivalence_holds
end LateralTheory.E.PointEvaluationWitness
