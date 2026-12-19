-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagPullI_full_17cd20c63b8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:55:11.159916+00:00
-- url     : https://prove2.me/submissions/82ad7373-e46a-44dc-967b-35c40ab9ad27

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_34.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagDiv_full_5630590106e0
import Theorems.hex_6d.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagPull_full_202b9c56bd47
import Theorems.hex_47.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagPullI_proof_6121e3a10573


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
namespace DiagPullI
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.DiagPullI.Statement :=
  GroundTheory.Heights₂.Heights.Inter.DiagPullI.proof GroundTheory.Heights₂.Heights.Inter.DiagDiv.full GroundTheory.Heights₂.Heights.Inter.DiagPull.full
end DiagPullI
end GroundTheory.Heights₂.Heights.Inter
