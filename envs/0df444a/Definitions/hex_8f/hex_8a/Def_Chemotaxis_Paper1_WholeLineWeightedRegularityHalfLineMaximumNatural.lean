-- Prove2me | Definitions.hex_8f.hex_8a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHalfLineMaximumNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityHalfLineMaximumNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:26.699526+00:00
-- url     : https://prove2.me/theorems/8f8a1d64-d83f-52b4-82c4-29f955f799f8
-- title:
--   Value Set and Supremum on a Closed Left Half-Line Slab
-- statement:
--   For real $T$ and $z_0$ and a real-valued function $u$, define the set of values on the closed slab $[0,T]\times(-\infty,z_0]$ and its real supremum by
--   $$
--   V=\{a\in\mathbb R\mid \exists t\in[0,T]\ \exists x\le z_0\quad u(t,x)=a\},\qquad M=\sup V.
--   $$
--
--   These definitions identify the quantity used in left-half-line maximum estimates. The value set includes the time endpoints and the spatial boundary $x=z_0$ without requiring the supremum to be attained.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHalfLineMaximumNatural.lean, lines 19-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Values assumed on the closed left-half-line slab `[0,T] × (-∞,z₀]`. -/
def leftHalfLineSlabValues
    (T z₀ : ℝ) (u : ℝ → ℝ → ℝ) : Set ℝ :=
  {a | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ x ∈ Set.Iic z₀, u t x = a}
/-- Supremum of the values on a closed left-half-line slab. -/
def leftHalfLineSlabSup
    (T z₀ : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  sSup (leftHalfLineSlabValues T z₀ u)
end Chemotaxis.Paper1
end
end


