-- Prove2me | solution 2 for CompanionTheory.ThKR.Mp.continuous_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:24.538526+00:00
-- url     : https://prove2.me/submissions/0beac62e-f75a-468f-8df2-7f44f0474592

import Definitions.hex_77.hex_1f.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_LocalLift
import Definitions.hex_7f.hex_1b.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_MetaplecticRepresentation_ContinuousOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology CompanionTheory.ThKR.LL
open scoped Real ContDiff
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Mp
variable (l : Type) [Fintype l] [DecidableEq l]
variable {l}
theorem solution : Continuous fun g : G l => ((pr g, fun f => om g f) : Sp l × (L2 l → L2 l)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
