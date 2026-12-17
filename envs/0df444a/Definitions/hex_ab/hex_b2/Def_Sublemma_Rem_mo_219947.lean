-- Prove2me | Definitions.hex_ab.hex_b2.Def_Sublemma_Rem_mo_219947
-- name    : Sublemma_Rem_mo_219947
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:52.540922+00:00
-- url     : https://prove2.me/theorems/abb2ab8b-64d6-59dc-bb13-3d6aca607134
-- title:
--   Helpers for mo:219947
-- statement:
--   Lean definitions for Cardinality of the product set `AB` for `A = {1..p-1}`, `B = {1..q-1}` (small primes).
--
--   Source: https://mathoverflow.net/questions/219947
-- source:
--   https://mathoverflow.net/questions/219947

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The set `AB = {a*b | 1 ≤ a ≤ p-1, 1 ≤ b ≤ q-1}`. -/
def prodSet (p q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 p ×ˢ Finset.Ioo 0 q).image (fun x => x.1 * x.2)

example : (prodSet 2 2).card = 1 := by decide +kernel
example : (prodSet 3 3).card = 3 := by decide +kernel

end Problem


