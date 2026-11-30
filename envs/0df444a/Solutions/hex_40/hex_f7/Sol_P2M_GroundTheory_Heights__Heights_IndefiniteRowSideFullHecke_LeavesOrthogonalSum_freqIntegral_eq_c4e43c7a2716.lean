-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_freqIntegral_eq_c4e43c7a2716
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:37.503375+00:00
-- url     : https://prove2.me/submissions/50efa156-08b1-4f75-a3bd-b73532082859

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_f5.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_ExistsIntOfIsIntegralThree
import Definitions.hex_e0.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_FourierTailEqEisRest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
open Complex
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
theorem _root_.solution (k : ℤ) (Y : ℝ) (s : ℂ) :
    freqIntegral k Y s = GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.freqIntegral k Y s := by
  rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
