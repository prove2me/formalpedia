-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_add_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:56.060193+00:00
-- url     : https://prove2.me/submissions/499e7fcf-4859-4205-9e0c-511577595751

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
theorem _root_.solution (f : R →+* R) {x y : R} (hx : f x = x) (hy : f y = y) :
    f (x + y) = x + y := by
  rw [map_add, hx, hy]
end GroundTheory.PAdicHodge.ACris
