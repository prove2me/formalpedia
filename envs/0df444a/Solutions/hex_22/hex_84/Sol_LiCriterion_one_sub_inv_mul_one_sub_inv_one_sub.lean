-- Prove2me | solution 1 for LiCriterion.one_sub_inv_mul_one_sub_inv_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:14.741775+00:00
-- url     : https://prove2.me/submissions/2f434fd5-0d32-4d8b-863c-478309c7036d

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (ρ : NontrivialZero) :
    (1 - 1 / ρ.val) * (1 - 1 / (1 - ρ.val)) = 1 := by
  have h0 : ρ.val ≠ 0 := NontrivialZero.ne_zero ρ
  have h1 : (1 : ℂ) - ρ.val ≠ 0 := sub_ne_zero.mpr (Ne.symm (NontrivialZero.ne_one ρ))
  field_simp
  ring
end LiCriterion
