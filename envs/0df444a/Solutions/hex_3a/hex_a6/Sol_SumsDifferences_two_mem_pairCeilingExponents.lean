-- Prove2me | solution 1 for SumsDifferences.two_mem_pairCeilingExponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:56.566122+00:00
-- url     : https://prove2.me/submissions/7958de2e-08ed-4a93-b764-8e714bf396b8

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : (2 : ℝ) ∈ pairCeilingExponents := by
  intro X Y
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have h1 : #(X - Y) ≤ #X * #Y := Finset.card_sub_le
  have h2 : #X ≤ #(X + Y) := card_le_card_add_right hY
  have h3 : #Y ≤ #(X + Y) := card_le_card_add_left hX
  have h4 : #(X - Y) ≤ #(X + Y) ^ 2 := h1.trans (by rw [sq]; exact Nat.mul_le_mul h2 h3)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast h4
end SumsDifferences
