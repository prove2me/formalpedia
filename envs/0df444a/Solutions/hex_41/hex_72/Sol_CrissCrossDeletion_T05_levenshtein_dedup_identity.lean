-- Prove2me | solution 1 for CrissCrossDeletion.T05_levenshtein_dedup_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:29:48.824002+00:00
-- url     : https://prove2.me/submissions/94ad4592-0d88-4487-bd32-8b1b0f7967fb

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (q L : Nat) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    (L * (q - 1) + 1) * (L * (q - 1) + 1) =
      (L * L * (q - 1) * (q - 1) + 2 * q - 1) + 2 * (L - 1) * (q - 1) := by
  cases q with
  | zero => omega
  | succ d =>
    cases L with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : (m + 1) * d * ((m + 1) * d) = (m + 1) * (m + 1) * d * d := by
        rw [← Nat.mul_assoc ((m + 1) * d) (m + 1) d]
        rw [Nat.mul_assoc (m + 1) d (m + 1), Nat.mul_comm d (m + 1), ← Nat.mul_assoc (m + 1) (m + 1) d]
      have h2 : (m + 1) * d * 1 = (m + 1) * d := Nat.mul_one _
      have h3 : 1 * ((m + 1) * d) = (m + 1) * d := Nat.one_mul _
      have h4 : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
      have h5 : 2 * m * d = 2 * (m * d) := Nat.mul_assoc _ _ _
      rw [h1, h2, h3, h4, h5]
      omega
