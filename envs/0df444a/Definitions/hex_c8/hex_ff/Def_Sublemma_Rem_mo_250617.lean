-- Prove2me | Definitions.hex_c8.hex_ff.Def_Sublemma_Rem_mo_250617
-- name    : Sublemma_Rem_mo_250617
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:13.984116+00:00
-- url     : https://prove2.me/theorems/c8ff67df-59c7-5ced-9ae1-be30a9ff8ec3
-- title:
--   Helpers for mo:250617
-- statement:
--   Lean definitions for Polya-type identity for the number of cycles of permutations, small `k`.
--
--   Source: https://mathoverflow.net/questions/250617
-- source:
--   https://mathoverflow.net/questions/250617

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Number of cycles of a permutation, counting fixed points as cycles of length one. -/
def cyc {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  Multiset.card π.cycleType + (Finset.univ.filter fun x => π x = x).card

end Problem


