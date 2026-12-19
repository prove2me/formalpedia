-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOrdOne_full_a906f0a36e5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:47:39.450197+00:00
-- url     : https://prove2.me/submissions/0b01cc57-c60f-4252-bba8-566114430b19

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_ea.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_full_079440f4a828
import Theorems.hex_19.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrdOne_proof_7791ecf12c7f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOrdOne
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagOrdOne.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagOrdOne.proof GroundTheory.Heights₂.Heights.Inter.DiagFormDiv.full
end DiagOrdOne
end GroundTheory.Heights₂.Heights.Inter
