-- Prove2me | solution 2 for CriticalSparseQ2.intSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:29:59.586027+00:00
-- url     : https://prove2.me/submissions/6864ecd8-f6e5-41fb-b5d2-41d470d723f5

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun k => f k - g k) = intSum m f - intSum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [intSum]
      rw [solution m f g]
      omega
