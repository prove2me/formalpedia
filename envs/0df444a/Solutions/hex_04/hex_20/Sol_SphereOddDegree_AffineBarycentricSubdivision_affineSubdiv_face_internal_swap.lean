-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_internal_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:53.397047+00:00
-- url     : https://prove2.me/submissions/1fdadb52-ac1c-4543-affd-ad7b398cdb55

import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Theorems.hex_6a.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
import Theorems.hex_41.hex_da.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_internal_swap_eq


set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) (x : Delta (n + 1))
    (hx : x (Fin.castSucc i) = 0) :
    affineSubdivMap (n + 1) π x =
      affineSubdivMap (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) x := by
  exact affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
    π ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
    (Fin.castSucc i) x hx
    (fun k hk => prefixBarycenter_internal_swap_eq π i k hk)
end SphereOddDegree.AffineBarycentricSubdivision
