-- Prove2me | solution 1 for AbelianRamsey.prefix_mono
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:20:10.500828+00:00
-- url     : https://prove2.me/submissions/f1e4cd28-1489-4b29-8ffb-cf44de80bb2a

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution {S : Nat → Nat} (hS : IsBinaryPrefix S) :
    ∀ a b, a ≤ b → S a ≤ S b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    have hs := hS.2 b
    change S a ≤ S (b + 1)
    omega
