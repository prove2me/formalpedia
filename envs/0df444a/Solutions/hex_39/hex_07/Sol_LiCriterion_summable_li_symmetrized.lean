-- Prove2me | solution 1 for LiCriterion.summable_li_symmetrized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:21:48.029706+00:00
-- url     : https://prove2.me/submissions/9aa9fe5f-acf6-4469-8f81-bffd5a1f3326

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_fb.hex_43.Thm_LiCriterion_liPairedSummand_eq
import Theorems.hex_e4.hex_71.Thm_LiCriterion_summable_weighted_Li_paired_summand_of_weighted_genus
import Theorems.hex_00.hex_8e.Thm_LiCriterion_xi_hasFiniteOrder
import Theorems.hex_8d.hex_eb.Thm_LiCriterion_xi_order_le_one
import Theorems.hex_77.hex_f1.Thm_LiCriterion_xi_weighted_genus_one_of_hadamard_order_one


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (n : ℕ) :
    Summable (fun ρ : NontrivialZero =>
      (analyticOrderNatAt riemannXi ρ.val : ℂ) *
        ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
          + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1)))) := by
  refine (summable_weighted_Li_paired_summand_of_weighted_genus
    (xi_weighted_genus_one_of_hadamard_order_one xi_hasFiniteOrder xi_order_le_one) n).congr
    fun ρ => ?_
  rw [liPairedSummand_eq]
end LiCriterion
