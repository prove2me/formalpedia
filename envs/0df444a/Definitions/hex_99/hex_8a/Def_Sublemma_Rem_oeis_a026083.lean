-- Prove2me | Definitions.hex_99.hex_8a.Def_Sublemma_Rem_oeis_a026083
-- name    : Sublemma_Rem_oeis_a026083
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:59.536378+00:00
-- url     : https://prove2.me/theorems/998a5067-c979-5d17-a2bc-4eb1355bd97b
-- title:
--   Helpers for oeis:a026083
-- statement:
--   Lean definitions for OEIS A026083: a conjectured P-recurrence for constrained lattice paths.
--
--   Source: https://oeis.org/A026083
-- source:
--   https://oeis.org/A026083

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The constrained paths of length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : Fin (n + 1) → ℤ | s 0 = 0 ∧ s (Fin.last _) = 0 ∧
    ∀ i : Fin n, (i.val < 3 → |s i.succ - s i.castSucc| = 1) ∧
      (3 ≤ i.val → |s i.succ - s i.castSucc| ≤ 1)}

end Problem


