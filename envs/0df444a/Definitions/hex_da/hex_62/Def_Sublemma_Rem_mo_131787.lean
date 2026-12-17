-- Prove2me | Definitions.hex_da.hex_62.Def_Sublemma_Rem_mo_131787
-- name    : Sublemma_Rem_mo_131787
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:37.024301+00:00
-- url     : https://prove2.me/theorems/da626445-aeb7-58a2-8e03-bef98f79d29b
-- title:
--   Helpers for mo:131787
-- statement:
--   Lean definitions for The LCA closure of k vertices of a rooted tree has at most 2k - 1 vertices.
--
--   Source: https://mathoverflow.net/questions/131787
-- source:
--   https://mathoverflow.net/questions/131787

import Mathlib

set_option autoImplicit false

namespace Problem

/-- One round of the LCA operator: add the lowest common ancestor of every pair. -/
def lcaStep {α : Type} [SemilatticeInf α] [DecidableEq α] (T : Finset α) : Finset α :=
  T ∪ (T ×ˢ T).image fun p => p.1 ⊓ p.2

end Problem


