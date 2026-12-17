-- Prove2me | Definitions.hex_47.hex_a7.Def_Sublemma_Rem_mo_420184
-- name    : Sublemma_Rem_mo_420184
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:14.163926+00:00
-- url     : https://prove2.me/theorems/47a75f1a-49f5-5d6a-b0cf-ebe73bdc9047
-- title:
--   Helpers for mo:420184
-- statement:
--   Lean definitions for Families of sets with parity conditions.
--
--   Source: https://mathoverflow.net/questions/420184
-- source:
--   https://mathoverflow.net/questions/420184

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The families S of subsets of Fin n in which every member lies in an odd number of members. -/
def F (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun S => ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card))

end Problem


