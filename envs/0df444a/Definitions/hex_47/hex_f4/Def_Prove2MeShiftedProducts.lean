-- Prove2me | Definitions.hex_47.hex_f4.Def_Prove2MeShiftedProducts
-- name    : Prove2MeShiftedProducts
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:14:56.909985+00:00
-- url     : https://prove2.me/theorems/47f47251-8b69-5564-9968-d446ccdd763b
-- title:
--   Hajdu–Sárközy multiplicative indecomposability of shifted products of powers — definitions
-- statement:
--   Finite modifications have finite symmetric difference and remain positive. The product set has no multiplicity. Root variables are positive and the shift is +1.
-- source:
--   Hajdu and Sárközy, On multiplicative decompositions of polynomial sequences II, Conjecture 1 and Problem 2′, https://www.impan.pl/shop/en/publication/transaction/download/product/112684

import Mathlib

namespace Prove2MeShiftedProducts

def Positive (S : Set ℕ) : Prop := S ⊆ Set.Ioi 0

def AtLeastTwo (S : Set ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def TotallyPrimitive (S : Set ℕ) : Prop :=
  ∀ T : Set ℕ, Positive T → ((S \ T) ∪ (T \ S)).Finite →
    ¬ ∃ A B : Set ℕ, Positive A ∧ Positive B ∧ AtLeastTwo A ∧ AtLeastTwo B ∧
      T = {m | ∃ a ∈ A, ∃ b ∈ B, m = a * b}


def shiftedProducts (k l : ℕ) : Set ℕ :=
  {n | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x^k * y^l + 1}

end Prove2MeShiftedProducts


