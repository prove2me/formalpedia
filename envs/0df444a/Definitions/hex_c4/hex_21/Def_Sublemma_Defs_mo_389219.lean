-- Prove2me | Definitions.hex_c4.hex_21.Def_Sublemma_Defs_mo_389219
-- name    : Sublemma_Defs_mo_389219
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:18.599477+00:00
-- url     : https://prove2.me/theorems/c4217759-a725-5ce8-939d-9e9e9c69d770
-- title:
--   Definitions for A unique preimage of the origin under each iterate
-- statement:
--   Supporting definitions for A unique preimage of the origin under each iterate.
-- source:
--   https://mathoverflow.net/questions/389219

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_389219
noncomputable def F (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2 - p.2 / 5 - 1, p.1)
end Sublemma.Defs.mo_389219


