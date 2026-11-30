-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.reads_le_L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:06:57.262422+00:00
-- url     : https://prove2.me/submissions/7426b4ee-6cd9-44a3-adb6-46354761df58

import Theorems.hex_cc.hex_8c.Thm_RecoveryStorage3SUM_Tradeoff_expansion_reads

set_option autoImplicit false

theorem solution (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ) (n δ L : ℝ)
    (hS : ∀ x ∈ S, x.1 ∈ Ahat) (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c)
    (hA : Ahat.card ≤ M.card) (hM : (M.card : ℝ) ≤ 2 * n ^ δ * Real.log n ^ 2)
    (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) :
    (S.card : ℝ) ≤ L := by
  have h := RecoveryStorage3SUM.Tradeoff.expansion_reads S M Ahat c hS hsplit hA
  have h' : (S.card : ℝ) ≤ 2 * M.card := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  linarith
