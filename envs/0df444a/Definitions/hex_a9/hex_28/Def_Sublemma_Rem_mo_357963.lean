-- Prove2me | Definitions.hex_a9.hex_28.Def_Sublemma_Rem_mo_357963
-- name    : Sublemma_Rem_mo_357963
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:08.4895+00:00
-- url     : https://prove2.me/theorems/a9280f21-2d10-59cb-b6bb-cc774c1757eb
-- title:
--   Helpers for mo:357963
-- statement:
--   Lean definitions for The primeness-measuring function delta(n): small values and the mod 4 observation.
--
--   Source: https://mathoverflow.net/questions/357963
-- source:
--   https://mathoverflow.net/questions/357963

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `δ(n)`: the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n`, `n ∣ a * b`. -/
def delta (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card

end Problem


