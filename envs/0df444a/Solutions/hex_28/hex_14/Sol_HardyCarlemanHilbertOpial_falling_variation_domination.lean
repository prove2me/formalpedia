-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.falling_variation_domination
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:10:33.980491+00:00
-- url     : https://prove2.me/submissions/582fe751-4516-4255-8912-c16ca1439cf2

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial 
theorem solution (y : Nat → Int) (N : Nat) (hyN : y N = 0) :
    sum1 (fun k => (y (k - 1) + y k) * negInc y k) N ≤ (sum1 (negInc y) N) ^ 2 := by
  have hp : ∀ k, 0 ≤ posInc y k := by
    intro k; unfold posInc; split_ifs with h <;> omega
  have hd : ∀ k, y k - y (k-1) = posInc y k - negInc y k := by
    intro k; unfold posInc negInc; split_ifs <;> omega
  have hn : ∀ k, 0 ≤ negInc y k := by
    intro k; unfold negInc; split_ifs with h <;> omega
  have mono : ∀ d k, k + d = N → y k + sum1 (negInc y) k ≤ y N + sum1 (negInc y) N := by
    intro d
    induction d with
    | zero => intro k hk; subst hk; simp
    | succ d ih =>
      intro k hk
      have := ih (k+1) (by omega)
      have h1 := hd (k+1)
      have h2 := hp (k+1)
      simp only [sum1, Nat.add_sub_cancel] at *
      omega
  have key : ∀ m, m ≤ N → sum1 (fun k => (y (k - 1) + y k) * negInc y k) m
      ≤ 2 * sum1 (negInc y) N * sum1 (negInc y) m - (sum1 (negInc y) m)^2 := by
    intro m
    induction m with
    | zero => intro _; simp [sum1]
    | succ n ih =>
      intro hm
      have ih := ih (by omega)
      have a1 := mono (N - n) n (by omega)
      have a2 := mono (N - (n+1)) (n+1) (by omega)
      have h3 := hn (n+1)
      simp only [sum1, Nat.add_sub_cancel] at *
      set A := sum1 (negInc y) n
      set T := sum1 (negInc y) N
      set q := negInc y (n+1)
      nlinarith [mul_le_mul_of_nonneg_right (show y n + y (n+1) ≤ 2*T - A - (A+q) by omega) h3]
  have := key N le_rfl
  nlinarith
