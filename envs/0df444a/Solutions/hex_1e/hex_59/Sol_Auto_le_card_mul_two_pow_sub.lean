-- Prove2me | solution 1 for Auto.le_card_mul_two_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:04.502476+00:00
-- url     : https://prove2.me/submissions/c0497754-be0d-405c-94ae-58340ab9e3a2

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    m ≤ k * 2 ^ (m - k) := by
  have aux : ∀ d : ℕ, k + d ≤ k * 2 ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      have h : k * (2 ^ d * 2) = 2 * (k * 2 ^ d) := by ring
      rw [h]
      generalize k * 2 ^ d = P at ih ⊢
      omega
  have := aux (m - k)
  omega
