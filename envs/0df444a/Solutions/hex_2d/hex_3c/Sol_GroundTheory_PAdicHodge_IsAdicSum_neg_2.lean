-- Prove2me | solution 2 for GroundTheory.PAdicHodge.IsAdicSum.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:22.582364+00:00
-- url     : https://prove2.me/submissions/9accdf38-4eff-43b4-8dba-455d6d11aa4c

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
variable {R : Type*} [CommRing R] (I : Ideal R)
variable {I}
namespace GroundTheory.PAdicHodge
namespace IsAdicSum
theorem _root_.solution {a : ℕ → R} {s : R} (hs : IsAdicSum I a s) :
    IsAdicSum I (fun n => -a n) (-s) := by
  simpa using hs.mul_left (-1)
end IsAdicSum
end GroundTheory.PAdicHodge
