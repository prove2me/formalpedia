-- Prove2me | Definitions.hex_7d.hex_a6.Def_Sublemma_Rem_mo_358119
-- name    : Sublemma_Rem_mo_358119
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:08.311265+00:00
-- url     : https://prove2.me/theorems/7da6cd2d-20da-5e4f-875c-0c719a913e65
-- title:
--   Helpers for mo:358119
-- statement:
--   Lean definitions for Admissible tuples with a given last element.
--
--   Source: https://mathoverflow.net/questions/358119
-- source:
--   https://mathoverflow.net/questions/358119

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A finite set of offsets is admissible: for every prime `q` some residue class `r`
avoids `q ∣ r + h` for all offsets `h`. -/
def Adm (S : Finset ℕ) : Prop := ∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h

end Problem


