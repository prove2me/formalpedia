-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_mul_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:57.813586+00:00
-- url     : https://prove2.me/submissions/b14c044b-8ef3-49c1-bd3d-bac3639a024c

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris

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
open GroundTheory.PAdicHodge.ACris
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (f : R →+* R) {a x : R} (ha : f a = a) (hx : f x = x) : f (a * x) = a * x := by
  rw [map_mul, ha, hx]
end GroundTheory.PAdicHodge.ACris
