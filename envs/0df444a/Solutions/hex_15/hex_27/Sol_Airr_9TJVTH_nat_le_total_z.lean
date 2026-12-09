-- Prove2me | solution 1 for Airr_9TJVTH.nat_le_total_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:19:44.899268+00:00
-- url     : https://prove2.me/submissions/4962f64b-1804-4b54-8f4e-a85177358b5a

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ k ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (k + 1))
    | succ m =>
      rcases ih m with h | h
      · exact Or.inl (Nat.succ_le_succ h)
      · exact Or.inr (Nat.succ_le_succ h)
