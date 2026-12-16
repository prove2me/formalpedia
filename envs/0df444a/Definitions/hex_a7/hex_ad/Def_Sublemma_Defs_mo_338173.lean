-- Prove2me | Definitions.hex_a7.hex_ad.Def_Sublemma_Defs_mo_338173
-- name    : Sublemma_Defs_mo_338173
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:22.587664+00:00
-- url     : https://prove2.me/theorems/a7ad50ec-ade1-5a11-ac6d-ac81128036ed
-- title:
--   Definitions for Newton sums for three integers
-- statement:
--   Supporting definitions for Newton sums for three integers.
-- source:
--   https://mathoverflow.net/questions/338173

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_338173
def P (e1 e2 e3 : ℤ) : ℕ → ℤ
  | 0 => e1
  | 1 => e1 ^ 2 - 2 * e2
  | 2 => e1 ^ 3 - 3 * e1 * e2 + 3 * e3
  | k + 3 => e1 * P e1 e2 e3 (k + 2) - e2 * P e1 e2 e3 (k + 1) + e3 * P e1 e2 e3 k
end Sublemma.Defs.mo_338173


