-- Prove2me | Definitions.hex_ee.hex_9c.Def_Sublemma_Rem_mo_279555
-- name    : Sublemma_Rem_mo_279555
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.405632+00:00
-- url     : https://prove2.me/theorems/ee9cd484-2d35-54af-9884-5e4bb0e23bc2
-- title:
--   Helpers for mo:279555
-- statement:
--   Lean definitions for The Cartan calculation for the dual-number example.
--
--   Source: https://mathoverflow.net/questions/279555
-- source:
--   https://mathoverflow.net/questions/279555

import Mathlib

set_option autoImplicit false

namespace Problem

def nilpotent (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0,1;0,0]

end Problem


