-- Prove2me | Definitions.hex_53.hex_87.Def_Kakeya_RowSum_Defs
-- name    : Kakeya_RowSum_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:36:23.422836+00:00
-- url     : https://prove2.me/theorems/5387ba9c-c3af-5eca-baf4-764a0171e20c
-- title:
--   RowSum — Kakeya definitions
-- statement:
--   Define the finite harmonic sum $H_N=\sum_{k=1}^N k^{-1}$ in the real-valued normalization used by the row-sum estimate.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya




/-- The harmonic sum, written in the form convenient for the reindexings below. -/
noncomputable def Hsum (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, (((k + 1 : ℕ)) : ℝ)⁻¹

end Kakeya


