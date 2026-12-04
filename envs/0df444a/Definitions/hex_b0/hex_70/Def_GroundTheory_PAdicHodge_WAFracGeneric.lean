-- Prove2me | Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
-- name    : GroundTheory_PAdicHodge_WAFracGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:07.782051+00:00
-- url     : https://prove2.me/theorems/b0701d0b-8372-5ea4-8096-6e8a51a5ff2f
-- title:
--   WAFrac Generic
-- statement:
--   Definitions and structural lemmas for WAFrac Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
namespace GroundTheory.PAdicHodge
open ACris
namespace WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
section Frac
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]
theorem le_comap_of_injective (f : R →+* R) (hf : Function.Injective f) :
    nonZeroDivisors R ≤ (nonZeroDivisors R).comap f := fun x hx =>
  mem_nonZeroDivisors_of_ne_zero fun h : f x = 0 =>
    nonZeroDivisors.ne_zero hx (hf (show f x = f 0 by rw [h, map_zero]))
def fracMap (f : R →+* R) (hf : Function.Injective f) : FractionRing R →+* FractionRing R :=
  IsLocalization.map (S := FractionRing R) (FractionRing R) f (le_comap_of_injective f hf)
end Frac
section Away
variable {G R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
end Away
end WAFrac
end GroundTheory.PAdicHodge


