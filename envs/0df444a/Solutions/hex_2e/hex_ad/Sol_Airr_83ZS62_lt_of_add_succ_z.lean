-- Prove2me | solution 1 for Airr_83ZS62.lt_of_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:37:38.894969+00:00
-- url     : https://prove2.me/submissions/260b255f-ecab-49a8-90ba-fc08737b0eea

import Theorems.hex_b3.hex_3e.Thm_Airr_83ZS62_succ_le_add_succ_z

open Airr_83ZS62

theorem solution {a b k : Nat} (h : a + Nat.succ k = b) : a < b := by
  have h1 : Nat.succ a ≤ a + Nat.succ k := succ_le_add_succ_z a k
  rw [h] at h1
  exact h1
