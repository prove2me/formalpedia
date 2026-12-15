-- Prove2me | solution 1 for Kloosterman.kloosterman_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:01.480168+00:00
-- url     : https://prove2.me/submissions/8716f715-89f2-4ca1-bd8d-dd4402a8a47f

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution : kloosterman (0 : ZMod q) 0 = q.totient := by
  simp [kloosterman, ZMod.card_units_eq_totient]
