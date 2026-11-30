-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_one_notMem_bigCellGL2_7f38e5390fc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:41.223564+00:00
-- url     : https://prove2.me/submissions/018c7147-6358-4337-be3a-5b0b4156374d

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (K : Type*) [Field K] : (1 : GL (Fin 2) K) ∉ bigCellGL2 K := by
  simp [bigCellGL2]
end GroundTheory.Heights₂.Theta
