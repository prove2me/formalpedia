-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocIntegral_full_832e54fa6071
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:45:43.179014+00:00
-- url     : https://prove2.me/submissions/cba99b60-cbd6-4cef-b676-d2c4e770b870

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_3c.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Inter_ValCentreZ_full_08da53dcf287
import Theorems.hex_96.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_full_69f5f2e2fdac
import Theorems.hex_ab.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocIntegral_proof_45390e266a45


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
namespace SemilocIntegral
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.SemilocIntegral.Statement :=
  GroundTheory.Heights₂.Heights.Inter.SemilocIntegral.proof GroundTheory.Heights₂.Heights.Inter.ValCentreZ.full GroundTheory.Heights₂.Heights.Inter.CentreOverW.full
end SemilocIntegral
end GroundTheory.Heights₂.Heights.Inter
