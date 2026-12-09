-- Prove2me | solution 1 for CriticalSparseQ2.intSum_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:30:22.786406+00:00
-- url     : https://prove2.me/submissions/028e7c09-946f-4efb-a408-0cf7d17056ab

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f : Nat → Int) (c : Int),
    intSum m (fun k => f k * c) = intSum m f * c
  | 0, _, _ => by simp [intSum]
  | m + 1, f, c => by
      simp only [intSum]
      rw [solution m f c, Int.add_mul]
