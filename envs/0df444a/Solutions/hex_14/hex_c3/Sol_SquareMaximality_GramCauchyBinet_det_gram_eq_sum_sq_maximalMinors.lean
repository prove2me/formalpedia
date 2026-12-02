-- Prove2me | solution 1 for SquareMaximality.GramCauchyBinet.det_gram_eq_sum_sq_maximalMinors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:37:17.072184+00:00
-- url     : https://prove2.me/submissions/c04a94ff-9eea-4044-9c04-bd3bdfe637c8

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Theorems.hex_c0.hex_53.Thm_SquareMaximality_GramCauchyBinet_det_gram_eq_sum_maximal_principal_gram_minors
import Theorems.hex_ee.hex_c4.Thm_SquareMaximality_GramCauchyBinet_det_principal_gram_eq_sq_maximalMinor

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
namespace SquareMaximality.GramCauchyBinet
theorem _root_.solution
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (B * Bᵀ) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card I),
        maximalMinor B s ^ 2 := by
  rw [det_gram_eq_sum_maximal_principal_gram_minors B]
  apply Finset.sum_congr rfl
  intro s hs
  exact det_principal_gram_eq_sq_maximalMinor B s
    (Finset.mem_powersetCard.mp hs).2
end SquareMaximality.GramCauchyBinet
