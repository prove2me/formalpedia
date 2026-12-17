-- Prove2me | Definitions.hex_0b.hex_e3.Def_Sublemma_Rem_mo_179424
-- name    : Sublemma_Rem_mo_179424
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:45.203931+00:00
-- url     : https://prove2.me/theorems/0be31f12-da9c-5cda-936f-a306d3875be5
-- title:
--   Helpers for mo:179424
-- statement:
--   Lean definitions for A no-three-collinear lattice set.
--
--   Source: https://mathoverflow.net/questions/179424
-- source:
--   https://mathoverflow.net/questions/179424

import Mathlib

set_option autoImplicit false

namespace Problem

def points (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p).image (fun x => (x, x ^ 2 % p))

end Problem


