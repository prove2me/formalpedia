-- Prove2me | solution 1 for BN.truncSq_sub_truncSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:14.289731+00:00
-- url     : https://prove2.me/submissions/fc31ebb6-667c-429a-9e27-cfe60d82cd53

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_cc.hex_42.Thm_BN_truncSq_eq_zero
import Theorems.hex_10.hex_0e.Thm_BN_truncSq_eq_sq

set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution {ti tj x : ℝ} (_hx : 0 ≤ x) (_hti : 0 < ti)
    (htij : ti ≤ tj) : 0 ≤ truncSq ti x - truncSq tj x := by
  rcases le_total x ti with hx_le_ti | hti_le_x
  · have hx_le_tj : x ≤ tj := hx_le_ti.trans htij
    rw [truncSq_eq_zero hx_le_ti, truncSq_eq_zero hx_le_tj, sub_zero]
  · rcases le_total x tj with hx_le_tj | htj_le_x
    · rw [truncSq_eq_sq hti_le_x, truncSq_eq_zero hx_le_tj, sub_zero]
      exact sq_nonneg _
    · rw [truncSq_eq_sq hti_le_x, truncSq_eq_sq htj_le_x, sq_sub_sq]
      have hdiff : x - ti - (x - tj) = tj - ti := by ring
      have hsum : x - ti + (x - tj) = 2 * x - ti - tj := by ring
      rw [hdiff, hsum]
      have : ti + tj ≤ x + x := add_le_add (htij.trans htj_le_x) htj_le_x
      exact mul_nonneg (by linarith [this]) (sub_nonneg.mpr htij)
end BN
