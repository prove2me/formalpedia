-- Prove2me | solution 1 for SphereOddDegree.rpAlpha_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:01:10.622162+00:00
-- url     : https://prove2.me/submissions/c5c209c2-276e-4c87-94f6-9cc155d6ffee

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (m : MonodromyFunctional n) :
    rpAlpha n m = rpAlphaOfFunctional n m.g := rfl
end SphereOddDegree
