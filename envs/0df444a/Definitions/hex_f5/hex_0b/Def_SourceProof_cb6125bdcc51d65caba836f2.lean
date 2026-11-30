-- Prove2me | Definitions.hex_f5.hex_0b.Def_SourceProof_cb6125bdcc51d65caba836f2
-- name    : SourceProof_cb6125bdcc51d65caba836f2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:06:56.451988+00:00
-- url     : https://prove2.me/theorems/f50b0f08-c4fb-558b-b38d-d6cf415dbc20
-- title:
--   Source proof: coe Fn sum smul
-- statement:
--   This module preserves the source proof of coe Fn sum smul in the Convex Weights development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L82-L90

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/

@[expose] public section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

namespace Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem _root_.Prove2MeSourceProof.h_cb6125bdcc51d65caba836f2 {μ : Measure Ω} {p : ℝ≥0∞} (s : Finset ℕ) (c : ℕ → ℝ)
    {h : ℕ → Ω → E} (hmem : ∀ m, MemLp (h m) p μ) :
    ⇑(∑ m ∈ s, c m • (hmem m).toLp (h m)) =ᵐ[μ] ∑ m ∈ s, c m • h m := by
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E p μ
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    exact (Lp.coeFn_add _ _).trans <|
      ((Lp.coeFn_smul _ _).trans ((hmem j).coeFn_toLp.const_smul (c j))).add ih
end Convexity


