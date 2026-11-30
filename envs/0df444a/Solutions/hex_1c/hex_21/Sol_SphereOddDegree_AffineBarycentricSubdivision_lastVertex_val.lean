-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:03.844736+00:00
-- url     : https://prove2.me/submissions/c46f8c42-9419-47f0-a5e6-d7b92281144c

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished

set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) : (lastVertex n).val = n + 1 := rfl
end SphereOddDegree.AffineBarycentricSubdivision
