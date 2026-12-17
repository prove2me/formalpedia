-- Prove2me | Definitions.hex_67.hex_56.Def_Sublemma_Rem_mo_253180
-- name    : Sublemma_Rem_mo_253180
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:56.234484+00:00
-- url     : https://prove2.me/theorems/67563373-86f8-53e9-9636-7b1dc3aba806
-- title:
--   Helpers for mo:253180
-- statement:
--   Lean definitions for Smallest group with a large independent set.
--
--   Source: https://mathoverflow.net/questions/253180
-- source:
--   https://mathoverflow.net/questions/253180

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The `k` distinct elements `s 0, …, s (k-1)` form an independent set. -/
def Indep {G : Type} [Group G] {k : ℕ} (s : Fin k → G) : Prop :=
  Function.Injective s ∧ ∀ (i : Fin k) (t : ℕ), 1 ≤ t → t ≤ k → ∀ b : Fin t → Fin k,
    (∃ j, b j ≠ i) → s i ^ t ≠ (List.ofFn fun j => s (b j)).prod

end Problem


