-- Prove2me | solution 1 for OV80.pow_v2Aux_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:17:43.669843+00:00
-- url     : https://prove2.me/submissions/25f3b596-55ce-421b-b1a0-c5763dad647b

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (fuel n : Nat) (hn : n > 0) : (2 ^ v2Aux fuel n) ∣ n := by
  induction fuel generalizing n with
  | zero =>
    simp [v2Aux]
  | succ fuel ih =>
    simp only [v2Aux]
    have hne : (n == 0) = false := by
      cases n with
      | zero => omega
      | succ _ => rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    if he : n % 2 = 0 then
      have hbe : (n % 2 == 0) = true := by simp [he]
      rw [hbe]
      simp only [↓reduceIte]
      have hpos : n / 2 > 0 := by omega
      have hdvd := ih (n / 2) hpos
      have hpow : 2 ^ (1 + v2Aux fuel (n / 2)) = 2 * 2 ^ v2Aux fuel (n / 2) := by
        rw [Nat.add_comm 1, Nat.pow_succ']
      rw [hpow]
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.mul_assoc, ← hq]
      omega
    else
      have hbe : (n % 2 == 0) = false := by simp [he]
      rw [hbe]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero]
      exact Nat.one_dvd n
