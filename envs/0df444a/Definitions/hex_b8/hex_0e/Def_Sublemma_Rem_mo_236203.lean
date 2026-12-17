-- Prove2me | Definitions.hex_b8.hex_0e.Def_Sublemma_Rem_mo_236203
-- name    : Sublemma_Rem_mo_236203
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:55.100488+00:00
-- url     : https://prove2.me/theorems/b80ecdae-dc02-55a4-a1bc-b9d15bb6b090
-- title:
--   Helpers for mo:236203
-- statement:
--   Lean definitions for The properties of Pos.
--
--   Source: https://mathoverflow.net/questions/236203
-- source:
--   https://mathoverflow.net/questions/236203

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Pos f n is the number of x with 1 <= x <= n and f x = f n. -/
def Pos (f : ℕ → ℕ) : ℕ → ℕ :=
  fun n => ((Finset.Icc 1 n).filter (fun x => f x = f n)).card

end Problem


