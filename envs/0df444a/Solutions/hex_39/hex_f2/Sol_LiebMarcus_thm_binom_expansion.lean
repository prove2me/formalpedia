-- Prove2me | solution 1 for LiebMarcus.thm_binom_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:42:22.644283+00:00
-- url     : https://prove2.me/submissions/91e4b220-fd19-4485-b3e5-bf0ef5447548

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_b9.hex_ce.Thm_LiebMarcus_choose_self
import Theorems.hex_da.hex_c7.Thm_LiebMarcus_sumRange_split_zero
import Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (q u v : Nat) :
    (u + v) ^ q = sumRange (fun k => choose q k * u ^ (q - k) * v ^ k) (q + 1) := by
  induction q with
  | zero => simp [sumRange, choose]
  | succ n ih =>
    have hpow : (u + v) ^ (n + 1) = (u + v) ^ n * u + (u + v) ^ n * v := by
      rw [Nat.pow_succ, Nat.mul_add]
    rw [hpow, ih]
    have hmulR : ∀ (m : Nat) (f : Nat → Nat) (c : Nat),
        sumRange f m * c = sumRange (fun k => f k * c) m := by
      intro m f c
      induction m with
      | zero => simp [sumRange]
      | succ r ihr => rw [sumRange_succ, sumRange_succ, Nat.add_mul, ihr]
    rw [hmulR, hmulR]
    rw [sumRange_split_zero (n + 1) (fun k => choose (n + 1) k * u ^ (n + 1 - k) * v ^ k)]
    rw [sumRange_split_zero n (fun k => choose n k * u ^ (n - k) * v ^ k * u)]
    rw [sumRange_succ (fun k => choose n k * u ^ (n - k) * v ^ k * v) n]
    rw [sumRange_succ (fun k => choose (n + 1) (k + 1) * u ^ (n + 1 - (k + 1)) * v ^ (k + 1)) n]
    have h0 : choose (n + 1) 0 * u ^ (n + 1 - 0) * v ^ 0 =
        choose n 0 * u ^ (n - 0) * v ^ 0 * u := by
      simp [choose, Nat.pow_succ]
    have htail : choose (n + 1) (n + 1) * u ^ (n + 1 - (n + 1)) * v ^ (n + 1) =
        choose n n * u ^ (n - n) * v ^ n * v := by
      rw [choose_self (n + 1), choose_self n]
      simp [Nat.pow_succ]
    have hsum_add : ∀ (m : Nat) (f g : Nat → Nat),
        sumRange f m + sumRange g m = sumRange (fun k => f k + g k) m := by
      intro m f g
      induction m with
      | zero => simp [sumRange]
      | succ r ihr => rw [sumRange_succ, sumRange_succ, sumRange_succ]; omega
    have hmid :
        sumRange (fun k => choose n (k + 1) * u ^ (n - (k + 1)) * v ^ (k + 1) * u) n +
        sumRange (fun k => choose n k * u ^ (n - k) * v ^ k * v) n =
        sumRange (fun k => choose (n + 1) (k + 1) * u ^ (n + 1 - (k + 1)) * v ^ (k + 1)) n := by
      rw [hsum_add]
      have hcong : ∀ (m : Nat) (f g : Nat → Nat),
          (∀ k, k < m → f k = g k) → sumRange f m = sumRange g m := by
        intro m f g hfg
        induction m with
        | zero => rfl
        | succ r ihr =>
          rw [sumRange_succ, sumRange_succ, ihr (fun k hk => hfg k (Nat.lt_succ_of_lt hk)),
              hfg r (Nat.lt_succ_self r)]
      apply hcong
      intro k hk
      simp only [choose]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub' : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      have hu : u ^ (n - (k + 1)) * v ^ (k + 1) * u = u ^ (n - k) * v ^ (k + 1) := by
        rw [hsub', Nat.mul_right_comm, ← Nat.pow_succ]
      have hv : v ^ k * v = v ^ (k + 1) := by rw [Nat.pow_succ]
      have t1 : choose n (k + 1) * u ^ (n - (k + 1)) * v ^ (k + 1) * u =
          choose n (k + 1) * (u ^ (n - k) * v ^ (k + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (u ^ (n - (k + 1))), hu]
      have t2 : choose n k * u ^ (n - k) * v ^ k * v =
          choose n k * (u ^ (n - k) * v ^ (k + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, hv]
      rw [t1, t2, ← Nat.add_mul, Nat.add_comm (choose n (k + 1)) (choose n k), Nat.mul_assoc]
    rw [h0, htail]
    omega
