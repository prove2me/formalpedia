-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_internal_swap_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:33.20184+00:00
-- url     : https://prove2.me/submissions/45c67eec-488e-44bd-bb5c-9936605acc90

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Theorems.hex_d4.hex_30.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_eq_of_prefix_reindex
import Theorems.hex_86.hex_db.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixVertex_internal_swap_reindex

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    prefixBarycenter (n + 1) π k =
      prefixBarycenter (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k := by
  classical
  rcases prefixVertex_internal_swap_reindex π i k hk with ⟨e, he⟩
  exact prefixBarycenter_eq_of_prefix_reindex e he
end SphereOddDegree.AffineBarycentricSubdivision
