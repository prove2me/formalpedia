-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.fracMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:36:06.582803+00:00
-- url     : https://prove2.me/submissions/671389c5-8f1f-4a56-b5e5-b55e21d53332

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric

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
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (f : R →+* R) (hf : Function.Injective f) (x : R) :
    fracMap f hf (algebraMap R (FractionRing R) x) = algebraMap R (FractionRing R) (f x) :=
  IsLocalization.map_eq (S := FractionRing R) (le_comap_of_injective f hf) x
end GroundTheory.PAdicHodge.WAFrac
