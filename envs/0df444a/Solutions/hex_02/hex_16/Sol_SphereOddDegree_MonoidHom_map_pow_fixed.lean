-- Prove2me | solution 1 for SphereOddDegree.MonoidHom.map_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:56.910946+00:00
-- url     : https://prove2.me/submissions/4b730243-5793-4c8f-9988-30c040683a15

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
namespace MonoidHom
theorem _root_.solution {M : Type*} [Monoid M] (φ : M →* M) {a : M}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by rw [map_pow, ha]
end MonoidHom
end SphereOddDegree
