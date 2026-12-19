-- Prove2me | Definitions.hex_5a.hex_4b.Def_mo_242958_d
-- name    : mo_242958_d
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-18T16:33:04.060434+00:00
-- url     : https://prove2.me/theorems/5a4ba0ba-fd6b-5556-a8f4-de274f685751
-- title:
--   mo_242958_d
-- statement:
--   Lean 4.33.1 formalization of mo:242958.
-- source:
--   mo-242958

import Definitions.hex_3a.hex_31.Def_mo_242958_Source
import Mathlib

noncomputable section
open Polynomial

def mo_242958_d (a : mo_242958_Source) : mo_242958_Source := (a.2 * X ^ 2, 0)


