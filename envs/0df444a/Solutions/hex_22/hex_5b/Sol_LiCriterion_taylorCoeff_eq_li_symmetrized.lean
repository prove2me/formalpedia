-- Prove2me | solution 1 for LiCriterion.taylorCoeff_eq_li_symmetrized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:01:19.287979+00:00
-- url     : https://prove2.me/submissions/9fbf8957-b863-425c-807d-d65fee1da218

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_d8.hex_8c.Thm_LiCriterion_taylorCoeff_eq_weighted_tsum
import Theorems.hex_fb.hex_43.Thm_LiCriterion_liPairedSummand_eq

set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (n : ℕ) :
    taylorCoeff riemannXi n
      = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) *
            ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
              + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1))) := by
  rw [taylorCoeff_eq_weighted_tsum n]
  congr 1
  refine tsum_congr fun ρ => ?_
  rw [liPairedSummand_eq]
end LiCriterion
