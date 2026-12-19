-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_LocRingDimOne_full_3b30dc992fe3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:49.212787+00:00
-- url     : https://prove2.me/submissions/767f6ba6-7d18-4fe8-9302-fec9d2671256

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_c8.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_full_02eb61a68dde
import Theorems.hex_68.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingNoeth_full_b95e5e43e22e
import Theorems.hex_a6.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingFrac_full_50af9300499c
import Theorems.hex_1b.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingLocal_full_08fbc2cb4d7b
import Theorems.hex_c1.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingDimOne_proof_4ff69c48c2d6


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
namespace LocRingDimOne
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.LocRingDimOne.Statement :=
  GroundTheory.Heights₂.Heights.Inter.LocRingDimOne.proof GroundTheory.Heights₂.Heights.Inter.LocRingFrac.full GroundTheory.Heights₂.Heights.Inter.LocRingNoeth.full GroundTheory.Heights₂.Heights.Inter.LocRingLocal.full GroundTheory.Heights₂.Heights.Inter.LocRingPow.full
end LocRingDimOne
end GroundTheory.Heights₂.Heights.Inter
