-- Prove2me | solution 1 for KSumFreeDilatesSharp.strictInc_init_all_lt_last
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:20:22.088582+00:00
-- url     : https://prove2.me/submissions/e0b7ca88-f4d9-4b5b-aacf-472902f5b85b

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_47.hex_24.Thm_KSumFreeDilatesSharp_strictInc_lt_last

open KSumFreeDilatesSharp

theorem solution : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → ∀ z, z ∈ initWith p xs → z < lastWith p xs
  | _, [], _, _, h => by cases h
  | p, x :: xs, ⟨hpx, htail⟩, z, hz => by
    cases hz with
    | head =>
      exact strictInc_lt_last p (x :: xs) ⟨hpx, htail⟩ (by intro h; cases h)
    | tail _ hmem =>
      exact solution x xs htail z hmem
