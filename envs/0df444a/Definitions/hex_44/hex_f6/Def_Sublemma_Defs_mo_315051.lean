-- Prove2me | Definitions.hex_44.hex_f6.Def_Sublemma_Defs_mo_315051
-- name    : Sublemma_Defs_mo_315051
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:28.579334+00:00
-- url     : https://prove2.me/theorems/44f65fbd-7655-5658-b811-d2d6771ce352
-- title:
--   Definitions for Subsets of countable unions of closed null sets
-- statement:
--   Supporting definitions for Subsets of countable unions of closed null sets.
-- source:
--   https://mathoverflow.net/questions/315051

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

namespace Sublemma.Defs.mo_315051
open MeasureTheory Set

def jordan : Set (Set ℝ) :=
  {s | Bornology.IsBounded s ∧ volume (frontier s) = 0}
end Sublemma.Defs.mo_315051


