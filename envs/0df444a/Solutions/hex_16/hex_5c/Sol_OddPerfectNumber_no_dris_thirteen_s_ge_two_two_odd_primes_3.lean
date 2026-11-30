-- Prove2me | solution 3 for OddPerfectNumber.no_dris_thirteen_s_ge_two_two_odd_primes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @cm_beta
-- created : 2026-09-22T11:56:26.717861+00:00
-- url     : https://prove2.me/submissions/c8838b88-54fc-4176-a47b-23ba83bea1b4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_87.hex_9c.Thm_OddPerfectNumber_no_dris_thirteen_core

theorem _root_.solution (p k m s : Nat) (hp : p.Prime) (hp2 : p != 2)
    (hp4 : p % 4 = 1) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hs2 : 2 ≤ s) (hs_not_even : ¬ Even s)
    (hk1 : 2 ≤ ((k + 1).primeFactors.erase 2).card) :
    ¬ (2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s ∧
      (∑ d ∈ (m ^ 2).divisors, d) = p ^ k * s) := by
  intro h
  have hs_dvd : s ∣ m ^ 2 := by
    have hodd : Odd s := (Nat.even_or_odd s).resolve_left hs_not_even
    have hcop : Nat.Coprime s 2 := Nat.coprime_two_right.2 hodd
    have hd2 : s ∣ m ^ 2 * 2 :=
      ⟨∑ d ∈ (p ^ k).divisors, d, by rw [mul_comm (m ^ 2) 2, h.1]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop hd2
  exact OddPerfectNumber.no_dris_thirteen_core p k m s hp hp2 hp4 hk4 hk13 hm hpm hs2
    hs_not_even hk1 hs_dvd h

#print axioms solution
