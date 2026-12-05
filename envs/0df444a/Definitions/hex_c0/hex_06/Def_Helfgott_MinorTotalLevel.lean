-- Prove2me | Definitions.hex_c0.hex_06.Def_Helfgott_MinorTotalLevel
-- name    : Helfgott_MinorTotalLevel
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T09:41:08.910207+00:00
-- url     : https://prove2.me/theorems/c006f96c-3cd6-5785-8b74-40161a997163
-- title:
--   Explicit truncation level r2book for the minor-arc numerical assembly
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach MinorArcs/MinorTotal.lean NumericsGoal witness

import Mathlib

/-!
# Explicit truncation level for the minor-arc numerical assembly

The level `r₂ = ⌊(2√(x/784))^{0.6}/2⌋` sits just below the admissible bound
`2 r₂ ≤ (2√(x/784))^{0.6}` of the repaired Theorem 13.2.1 and, for `x ≥ 4.9·10²⁶`,
satisfies every arithmetic side condition of the numerical core while keeping the
assembly functional `Mexpr(x, r₂)` below `1.007`.
-/

namespace Helfgott

noncomputable def r2book (x : ℝ) : ℕ :=
  Nat.floor ((2 * Real.sqrt (x / 784)) ^ (0.6 : ℝ) / 2)

end Helfgott


