-- Prove2me | solution 1 for LiCriterion.xi_factorization_prod_with_multiplicity_of_hadamard_order_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:42.937791+00:00
-- url     : https://prove2.me/submissions/b2a1e1ec-3222-486e-a7c3-305516fe97ce

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_3b.hex_92.Def_Hadamard_General
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Theorems.hex_1b.hex_19.Thm_LiCriterion_xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
import Theorems.hex_86.hex_81.Thm_LiCriterion_xi_hadamard_factorization_with_multiplicity
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity

set_option autoImplicit false
open Complex
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    xi_factorization_prod_with_multiplicity := by
  obtain ⟨a, b, hξ⟩ := xi_hadamard_factorization_with_multiplicity hfinite horder
  refine ⟨a, b, ?_⟩
  intro s
  simpa using hξ s
end LiCriterion
