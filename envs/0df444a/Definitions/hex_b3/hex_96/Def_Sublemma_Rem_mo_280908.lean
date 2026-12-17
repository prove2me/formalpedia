-- Prove2me | Definitions.hex_b3.hex_96.Def_Sublemma_Rem_mo_280908
-- name    : Sublemma_Rem_mo_280908
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.586567+00:00
-- url     : https://prove2.me/theorems/b3968a92-2de1-51f4-b56f-495e75e55871
-- title:
--   Helpers for mo:280908
-- statement:
--   Lean definitions for Inverting a cross-ratio by swapping two points.
--
--   Source: https://mathoverflow.net/questions/280908
-- source:
--   https://mathoverflow.net/questions/280908

import Mathlib

set_option autoImplicit false

namespace Problem

def cr (a b c d : ℚ) : ℚ := ((a-c)*(b-d))/((a-d)*(b-c))

end Problem


