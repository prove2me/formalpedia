-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_lt_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:24.660493+00:00
-- url     : https://prove2.me/submissions/ba23248c-6a73-4e29-94e2-f00baf52a53c

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_83.hex_11.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_antitone
import Theorems.hex_b8.hex_e7.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_strict_drop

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
    (x : Delta n) (r : Fin n) (hr : 0 < x r.castSucc)
    (s : Fin (n + 1)) (hrs : r.castSucc < s) :
    affineSubdivMap n pi x (pi s) <
      affineSubdivMap n pi x (pi r.castSucc) := by
  have hrsucc : r.succ <= s := by
    exact Fin.castSucc_lt_iff_succ_le.mp hrs
  exact lt_of_le_of_lt
    (affineSubdivMap_perm_antitone n pi x hrsucc)
    (affineSubdivMap_perm_strict_drop n pi x r hr)
end SphereOddDegree.AffineBarycentricSubdivision
