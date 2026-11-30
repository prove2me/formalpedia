-- Prove2me | solution 1 for Erdos274.exactCovering_sum_inv_index_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:49.760462+00:00
-- url     : https://prove2.me/submissions/af78f8bd-a2ec-4f3b-a815-1823dec48979

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_de.hex_58.Thm_Erdos274_exactCovering_sum_natCard_parts

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution (P : Group.ExactCovering G ι) :
    ∑ i, ((P.parts i).index : ℚ)⁻¹ = 1 := by
  classical
  have hG0 : (Nat.card G : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsumQ :
      ∑ i, (Nat.card (P.parts i) : ℚ) = (Nat.card G : ℚ) := by
    exact_mod_cast exactCovering_sum_natCard_parts P
  calc
    ∑ i, ((P.parts i).index : ℚ)⁻¹ =
        ∑ i, (Nat.card (P.parts i) : ℚ) / (Nat.card G : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inv_eq_one_div]
      apply (div_eq_div_iff
        (Nat.cast_ne_zero.mpr (P.parts i).index_ne_zero_of_finite) hG0).2
      norm_num
      exact_mod_cast (P.parts i).card_mul_index.symm
    _ = (∑ i, (Nat.card (P.parts i) : ℚ)) / (Nat.card G : ℚ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = 1 := by rw [hsumQ, div_self hG0]
end Erdos274
