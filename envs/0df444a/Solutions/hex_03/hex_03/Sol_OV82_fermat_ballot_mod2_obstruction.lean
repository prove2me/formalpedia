-- Prove2me | solution 1 for OV82.fermat_ballot_mod2_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:45:22.927097+00:00
-- url     : https://prove2.me/submissions/ae6d0022-154c-4067-975e-39ba5051bca2

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_62.hex_e4.Thm_OV82_binom_one
import Theorems.hex_40.hex_53.Thm_OV82_binom_pow2_even
import Theorems.hex_29.hex_2b.Thm_OV82_sumRange_mod2_congr

open OV82

theorem solution (a : Nat) (ha : a ≥ 2) (g : Nat → Int)
    (hg0 : g 0 = 0 ∨ g 0 = 1) (hg1 : g 1 = 0 ∨ g 1 = 1)
    (hbal : ballotSum (2 ^ (a - 1)) g = 0) :
    g 0 = g 1 := by
  have h2m : 2 * 2 ^ (a - 1) = 2 ^ a := by
    have ha1 : a = (a - 1) + 1 := by omega
    have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
      calc 2 ^ a = 2 ^ ((a - 1) + 1) := by rw [← ha1]
        _ = 2 ^ (a - 1) * 2 := Nat.pow_succ 2 (a - 1)
    omega
  have hm_ge2 : 2 ≤ 2 ^ (a - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm_lt : 2 ^ (a - 1) < 2 ^ a := by omega
  unfold ballotSum at hbal
  let term : Nat → Int := fun k =>
    if k == 0 then 0
    else altSign k * ((binom (2 * 2 ^ (a - 1)) k : Int) -
                      (binom (2 * 2 ^ (a - 1)) (k - 1) : Int)) * g k
  have hsum_mod : sumRange term (2 ^ (a - 1)) % 2 = g 1 % 2 := by
    let target : Nat → Int := fun k => if k == 1 then g 1 else 0
    have hcongr : sumRange term (2 ^ (a - 1)) % 2 = sumRange target (2 ^ (a - 1)) % 2 := by
      apply sumRange_mod2_congr
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [term, target]
      · by_cases hk1 : k = 1
        · subst hk1
          have h0 : binom (2 ^ a) 0 = 1 := by cases (2 ^ a) <;> rfl
          have hpow_even : (2 ^ a : Nat) % 2 = 0 := by rw [← h2m]; omega
          have hterm1 : term 1 = -(((2 ^ a : Nat) : Int) - 1) * g 1 := by
            simp only [term, h2m, binom_one, h0, altSign]
            simp
          have htarg1 : target 1 = g 1 := by simp [target]
          rw [hterm1, htarg1]
          rcases hg1 with h1 | h1 <;> (rw [h1]; omega)
        · have hk2 : 2 ≤ k := by omega
          have hev1 : binom (2 ^ a) k % 2 = 0 := binom_pow2_even a k (by omega) (by omega)
          have hev2 : binom (2 ^ a) (k - 1) % 2 = 0 := binom_pow2_even a (k - 1) (by omega) (by omega)
          have hdiff_ev : ((binom (2 * 2 ^ (a - 1)) k : Int) -
                           (binom (2 * 2 ^ (a - 1)) (k - 1) : Int)) % 2 = 0 := by
            rw [h2m]; omega
          have htarget0 : target k = 0 := by simp [target, hk1]
          rw [htarget0]
          have hterm_eq : term k =
              altSign k * ((binom (2 * 2 ^ (a - 1)) k : Int) -
                           (binom (2 * 2 ^ (a - 1)) (k - 1) : Int)) * g k := by
            simp [term, hk0]
          rw [hterm_eq]
          have hdiv : (2 : Int) ∣ ((binom (2 * 2 ^ (a - 1)) k : Int) -
                                   (binom (2 * 2 ^ (a - 1)) (k - 1) : Int)) :=
            Int.dvd_of_emod_eq_zero hdiff_ev
          rcases hdiv with ⟨q, hq⟩
          rw [hq]
          have hfac : altSign k * (2 * q) * g k = 2 * (altSign k * q * g k) := by
            rw [Int.mul_left_comm (altSign k) 2 q, Int.mul_assoc]
          rw [hfac]
          exact Int.mul_emod_right 2 _
    have ht_eval : ∀ m, 1 ≤ m → sumRange target m = g 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        simp only [sumRange]
        by_cases hm0 : m = 0
        · subst hm0; simp [sumRange, target]
        · rw [ihm (by omega)]
          have : target (m + 1) = 0 := by simp [target, hm0]
          rw [this, Int.add_zero]
    rw [hcongr, ht_eval (2 ^ (a - 1)) (by omega)]
  change g 0 + sumRange term (2 ^ (a - 1)) = 0 at hbal
  rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
  · rw [h0, h1]
  · rw [h0] at hbal; rw [h1] at hsum_mod; omega
  · rw [h0] at hbal; rw [h1] at hsum_mod; omega
  · rw [h0, h1]
