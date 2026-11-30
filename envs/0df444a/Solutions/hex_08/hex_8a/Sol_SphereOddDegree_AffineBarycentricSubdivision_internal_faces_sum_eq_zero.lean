-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.internal_faces_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:44:10.203682+00:00
-- url     : https://prove2.me/submissions/944f9886-868d-40fb-a4ad-0679fa4339f4

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Theorems.hex_eb.hex_76.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_internal_swap_eq
import Theorems.hex_ae.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_internalSwap_involutive
import Theorems.hex_07.hex_ba.Thm_SphereOddDegree_AffineBarycentricSubdivision_internalSwap_ne
import Theorems.hex_23.hex_c1.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_double_sum_cancel
import Theorems.hex_a7.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSignCoeff_adjacent_swap


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        ∑ i : Fin (n + 1),
          permSignCoeff R π •
            ((-1 : R) ^ (Fin.castSucc i).val •
              chainGenerator R X n
                (AlexanderWhitney.faceSimplex X n (Fin.castSucc i)
                  (barycentricSubdivSimplex X (n + 1) π σ)))) = 0 := by
  apply internal_faces_double_sum_cancel
    (swapFor := fun i π => (Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
    (hswap_invol := fun i => internalSwap_involutive i)
    (hswap_ne := fun i π => internalSwap_ne i π)
  intro i π
  rw [permSignCoeff_adjacent_swap,
    ← faceSimplex_internal_swap_eq X n π i σ]
  rw [neg_smul]
end SphereOddDegree.AffineBarycentricSubdivision
