-- Prove2me | solution 1 for ColomboGeneralK2.OddSlidingRootBasis.det_vandermonde_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:52.943447+00:00
-- url     : https://prove2.me/submissions/e4f537ca-8ae9-4793-be98-c00a8afd83f7

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
namespace ColomboGeneralK2.OddSlidingRootBasis
theorem _root_.solution {q : ℕ} {y : Fin q → F} (hy : StrictMono y) :
    0 < (Matrix.vandermonde y).det := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hy (Finset.mem_Ioi.mp hj))
end ColomboGeneralK2.OddSlidingRootBasis
