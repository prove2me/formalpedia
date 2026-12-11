-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_cubic_e3_constant_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:38:48.143638+00:00
-- url     : https://prove2.me/submissions/6cc99e44-24f9-4069-abe8-ed72d17b7307

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (d m : Nat) (hd : 3 ≤ d) (hmd : d ≤ m) :
    2 ≤ 3 * (m - 2) * (d - 1) - 4 := by
  have h1 : 1 ≤ m - 2 := by omega
  have h2 : 2 ≤ d - 1 := by omega
  have h3 : 2 ≤ (m - 2) * (d - 1) := by
    calc 2 = 1 * 2 := by decide
      _ ≤ (m - 2) * (d - 1) := Nat.mul_le_mul h1 h2
  rw [Nat.mul_assoc]; omega
