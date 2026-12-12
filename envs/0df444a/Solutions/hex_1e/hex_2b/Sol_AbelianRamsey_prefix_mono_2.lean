-- Prove2me | solution 2 for AbelianRamsey.prefix_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:21:04.113514+00:00
-- url     : https://prove2.me/submissions/463973c5-5b39-4ba4-8aa6-9f9a2205357c

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {S : Nat → Nat} (hS : IsBinaryPrefix S) :
    ∀ a b, a ≤ b → S a ≤ S b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change S a ≤ S (k + 1)
    rcases hS.2 k with h0 | h1
    · omega
    · omega
