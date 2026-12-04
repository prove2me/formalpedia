-- Prove2me | solution 1 for GroundTheory.PAdicHodge.map_eq_zero_of_pow_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:32:50.404848+00:00
-- url     : https://prove2.me/submissions/1bd73337-bd39-46fb-b6b6-894ede6b5984

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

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
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [IsDomain T] (g : S →+* T) {c z : S} {d : ℕ}
    (h : c ^ d * z = 0) (hc : g c ≠ 0) : g z = 0 := by
  have h1 := congrArg g h
  rw [map_mul, map_pow, map_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hc)
end GroundTheory.PAdicHodge
