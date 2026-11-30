-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:22.74525+00:00
-- url     : https://prove2.me/submissions/5a4b3fa6-0a49-4242-a8aa-559934f2669f

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ)
    (πs : Fin 0 → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    iterVertices n 0 πs V = V := rfl
end SphereOddDegree.BarycentricSubdivisionDiameter
