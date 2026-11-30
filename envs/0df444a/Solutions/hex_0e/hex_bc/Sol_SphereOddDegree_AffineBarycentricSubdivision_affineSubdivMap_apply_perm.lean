-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:25.299455+00:00
-- url     : https://prove2.me/submissions/a31ebbe3-11be-4191-8ea3-0ddf41b177be

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_4d.hex_55.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_apply_perm
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin (n + 1)) :
    affineSubdivMap n pi x (pi r) =
      ∑ k : Fin (n + 1),
        if r.1 <= k.1 then x k * (k.1 + 1 : Real)⁻¹ else 0 := by
  rw [affineSubdivMap_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [prefixBarycenter_apply_perm]
  split_ifs <;> ring
end SphereOddDegree.AffineBarycentricSubdivision
