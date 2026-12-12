-- Prove2me | solution 1 for Airr_8Q9A9K.mod27_famV_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:23:46.379795+00:00
-- url     : https://prove2.me/submissions/dfb17439-f6b2-4d63-b1de-c79f96bd43d6

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem solution :
    ∀ a b : Fin 27, b.val % 3 ≠ 0 → (a.val ^ 3 + b.val ^ 4) % 27 = 0 →
      (3 * a.val + 2 * b.val ^ 2 + 1) % 27 = 0 := by
  decide
