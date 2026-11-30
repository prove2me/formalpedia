-- Prove2me | solution 1 for SphereOddDegree.cochainPow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:30.641239+00:00
-- url     : https://prove2.me/submissions/5533de2a-97b8-4cc9-84fc-370b290ea28c

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Theorems.hex_18.hex_37.Thm_SphereOddDegree_cochainPow_naturality


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {X : TopCat.{0}} (f : X ⟶ X)
    (φ : singularCochainGroup R X 1) (hφ : cochainPullback f 1 φ = φ) (n : ℕ) :
    cochainPullback f n (cochainPow φ n) = cochainPow φ n := by
  rw [cochainPow_naturality, hφ]
end SphereOddDegree
