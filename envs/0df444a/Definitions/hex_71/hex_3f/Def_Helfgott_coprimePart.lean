-- Prove2me | Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
-- name    : Helfgott_coprimePart
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T13:00:11.779585+00:00
-- url     : https://prove2.me/theorems/713f9f4d-70ff-527d-8422-d5d3bf992b0c
-- title:
--   Coprime part of a coefficient sequence
-- statement:
--   For q : N and c : N -> C, coprimePart q c n equals c n when n is coprime to q and 0 otherwise. Used to split exponential sums over residue classes modulo q.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap.lean, definition coprimePart (line 71)

import Mathlib

namespace Helfgott

/-- The part of a coefficient sequence supported on the integers coprime to `q`. -/
def coprimePart (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if Nat.Coprime n q then c n else 0

end Helfgott


