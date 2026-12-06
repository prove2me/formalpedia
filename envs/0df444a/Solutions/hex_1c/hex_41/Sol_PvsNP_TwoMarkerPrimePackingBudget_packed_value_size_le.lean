-- Prove2me | solution 1 for PvsNP.TwoMarkerPrimePackingBudget.packed_value_size_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:54:11.741742+00:00
-- url     : https://prove2.me/submissions/825ef696-d56d-47a5-8ac1-a89a7199783c

import Mathlib

set_option autoImplicit false

namespace PvsNP.TwoMarkerPrimePackingBudget

/-- A validated directory constrains every packed tape word, independently
of the order in which the simulator reads and writes its virtual cells. -/
theorem packed_value_le {ι : Type*} (cells : Finset ι) (width symbol : ι → ℕ)
    (maxSymbol budget : ℕ) (symbols : ∀ i ∈ cells, symbol i ≤ maxSymbol)
    (bits : (∑ i ∈ cells, (width i).size) ≤ budget) :
    (∏ i ∈ cells, width i ^ symbol i) ≤ 2 ^ (maxSymbol * budget) := by
  calc
    (∏ i ∈ cells, width i ^ symbol i) ≤
        ∏ i ∈ cells, 2 ^ (maxSymbol * (width i).size) := by
      apply Finset.prod_le_prod'
      intro i member
      have fits : width i < 2 ^ (width i).size := Nat.size_le.mp le_rfl
      calc
        width i ^ symbol i ≤ (2 ^ (width i).size) ^ symbol i :=
          Nat.pow_le_pow_left fits.le _
        _ = 2 ^ ((width i).size * symbol i) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (maxSymbol * (width i).size) := by
          apply Nat.pow_le_pow_right (by decide)
          rw [Nat.mul_comm maxSymbol]
          exact Nat.mul_le_mul_left _ (symbols i member)
    _ = 2 ^ ∑ i ∈ cells, maxSymbol * (width i).size :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (maxSymbol * budget) := by
      rw [← Finset.mul_sum]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ bits)

end PvsNP.TwoMarkerPrimePackingBudget

open PvsNP.TwoMarkerPrimePackingBudget

/-- Bit-length verification followed by the bounded-width directory check
gives a log-square bound on the number of bits needed for either counter. -/
theorem solution {ι : Type*} (cells : Finset ι) (width symbol : ι → ℕ)
    (maxSymbol h padding inputLength : ℕ)
    (symbols : ∀ i ∈ cells, symbol i ≤ maxSymbol)
    (widthBits : (∑ i ∈ cells, (width i).size) ≤ h^2)
    (checkedPadding : h ≤ padding.size) (paddingFits : padding ≤ inputLength) :
    (∏ i ∈ cells, width i ^ symbol i).size ≤
      maxSymbol * (inputLength.log2 + 1)^2 + 1 := by
  have paddingBound : h ≤ inputLength.log2 + 1 :=
    (checkedPadding.trans (Nat.size_le_size paddingFits)).trans
      (Nat.size_le.mpr Nat.lt_log2_self)
  have budget : (∑ i ∈ cells, (width i).size) ≤ (inputLength.log2 + 1)^2 :=
    widthBits.trans (Nat.pow_le_pow_left paddingBound _)
  apply Nat.size_le.mpr
  apply (packed_value_le cells width symbol maxSymbol _ symbols budget).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
