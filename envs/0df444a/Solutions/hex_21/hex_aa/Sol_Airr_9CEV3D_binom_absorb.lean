-- Prove2me | solution 1 for Airr_9CEV3D.binom_absorb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:53:30.096535+00:00
-- url     : https://prove2.me/submissions/e5256c86-5347-4471-ab5c-261f8df1b2eb

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_29.hex_c8.Thm_Airr_9CEV3D_binom_one
import Theorems.hex_1a.hex_c3.Thm_Airr_9CEV3D_binom_self
import Theorems.hex_a6.hex_0a.Thm_Airr_9CEV3D_binom_zero

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * binom n k = n * binom (n - 1) (k - 1) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp [binom_one, binom_zero]
      | succ k'' =>
        rcases Nat.lt_or_eq_of_le hkn with hlt | heq
        · have h1 := ih (k'' + 1) (by omega) (by omega)
          have h2 := ih (k'' + 2) (by omega) (by omega)
          simp only [binom, Nat.succ_sub_one] at h1 h2 ⊢
          have h3 : (k'' + 2) * (binom n (k'' + 1) + binom n (k'' + 2)) =
              ((k'' + 1) * binom n (k'' + 1) + binom n (k'' + 1)) +
              (k'' + 2) * binom n (k'' + 2) := by
            rw [Nat.mul_add (k'' + 2), Nat.add_mul (k'' + 1) 1, Nat.one_mul]
          rw [h3, h1, h2]
          cases n with
          | zero => omega
          | succ n' =>
            simp only [Nat.succ_sub_one] at ⊢
            have hadd : (n' + 1) * binom n' k'' + binom (n' + 1) (k'' + 1) +
                (n' + 1) * binom n' (k'' + 1) =
                (n' + 1) * (binom n' k'' + binom n' (k'' + 1)) +
                binom (n' + 1) (k'' + 1) := by
              rw [Nat.mul_add (n' + 1)]
              omega
            rw [hadd]
            have hp : binom n' k'' + binom n' (k'' + 1) = binom (n' + 1) (k'' + 1) := rfl
            rw [hp]
            rw [Nat.add_mul (n' + 1) 1, Nat.one_mul]
        · have heq2 : k'' + 2 = n + 1 := by omega
          rw [heq2, binom_self]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub, binom_self]
