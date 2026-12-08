-- Prove2me | solution 1 for Airr_9Q3TDC.lt_of_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:57:07.572585+00:00
-- url     : https://prove2.me/submissions/e13453ca-0101-4775-be15-b27d07f5504c

import Theorems.hex_94.hex_0c.Thm_Airr_9Q3TDC_succ_le_add_succ_z

open Airr_9Q3TDC

theorem solution {a b k : Nat} (h : a + Nat.succ k = b) : a < b := by
  have h1 : Nat.succ a ≤ a + Nat.succ k := succ_le_add_succ_z a k
  rw [h] at h1
  exact h1
