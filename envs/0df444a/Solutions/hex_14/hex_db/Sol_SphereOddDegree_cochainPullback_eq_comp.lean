-- Prove2me | solution 1 for SphereOddDegree.cochainPullback_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:07.780997+00:00
-- url     : https://prove2.me/submissions/d3866a1f-e20c-4bfa-a593-414a7aac414e

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
variable {X Y : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) :
    cochainPullback f n φ = (chainMapZMod2 f).f n ≫ φ := rfl
end SphereOddDegree
