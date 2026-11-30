-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.slidingRoot_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:06.902135+00:00
-- url     : https://prove2.me/submissions/7fdf7db3-d692-4915-bdd1-579f9f8a56ca

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution (q : ℕ) (A B : ℕ → R) (v : Fin q) :
    (slidingRoot q A B v).natDegree = q - 1 := by
  classical
  rw [slidingRoot,
    (monic_prod_of_monic (range (v : ℕ)) _
      fun h _ ↦ monic_X_sub_C (B h)).natDegree_mul
        (monic_prod_of_monic (Ico ((v : ℕ) + 1) q) _
          fun h _ ↦ monic_X_sub_C (A h))]
  simp only [natDegree_finsetProd_X_sub_C_eq_card, card_range, Nat.card_Ico]
  omega
end ColomboGeneralK2.OddSlidingRootBasis
