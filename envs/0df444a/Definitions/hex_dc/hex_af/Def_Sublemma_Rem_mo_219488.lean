-- Prove2me | Definitions.hex_dc.hex_af.Def_Sublemma_Rem_mo_219488
-- name    : Sublemma_Rem_mo_219488
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:51.090744+00:00
-- url     : https://prove2.me/theorems/dcafc77e-4365-5f04-8340-be743174d4c9
-- title:
--   Helpers for mo:219488
-- statement:
--   Lean definitions for A two-dimensional commutator norm.
--
--   Source: https://mathoverflow.net/questions/219488
-- source:
--   https://mathoverflow.net/questions/219488

import Mathlib

set_option autoImplicit false

namespace Problem

def symmetricMatrix (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![a,b],![b,d]]
def ones : Matrix (Fin 2) (Fin 2) ℝ := ![![1,1],![1,1]]

end Problem


