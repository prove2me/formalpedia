-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.fracMap_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:07.383576+00:00
-- url     : https://prove2.me/submissions/6ff332c8-e32e-4d93-975d-749976430e34

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Theorems.hex_28.hex_44.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_algebraMap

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
theorem _root_.solution (f : R →+* R) (hf : Function.Injective f) (n : ℕ) (x : R) :
    (fracMap f hf)^[n] (algebraMap R (FractionRing R) x) = algebraMap R (FractionRing R) (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fracMap_algebraMap, Function.iterate_succ_apply']
end GroundTheory.PAdicHodge.WAFrac
