-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagDiv_full_5630590106e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:52:32.935106+00:00
-- url     : https://prove2.me/submissions/92c6f32f-f0e9-4cab-a673-4169b9677668

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_b0.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagForms_full_a909fda8435b
import Theorems.hex_c8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_full_1a4bbdb4dac1
import Theorems.hex_34.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagDiv_proof_bffe75c3999a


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
namespace DiagDiv
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagDiv.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagDiv.proof GroundTheory.Heights₂.Heights.Inter.DiagForms.full GroundTheory.Heights₂.Heights.Inter.DiagOrd.full
end DiagDiv
end GroundTheory.Heights₂.Heights.Inter
