-- Prove2me | solution 1 for TDudley.telescoping_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:40:38.07773+00:00
-- url     : https://prove2.me/submissions/e2d2a7ba-445f-400b-bd93-e966d2e134b6

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*}
  {L : ℕ} (hL : 1 ≤ L)
  (gamma : ℕ → α)
  (X : α → ℝ) :
  |X (gamma L) - X (gamma 1)| ≤ ∑ k ∈ Finset.range (L - 1), |X (gamma (k + 2)) - X (gamma (k + 1))| := by
    induction' L with L ih;
    · contradiction;
    · rcases L with ( _ | L ) <;> simp_all +decide [ Finset.sum_range_succ ];
      cases abs_cases ( X ( gamma ( L + 2 ) ) - X ( gamma 1 ) ) <;> cases abs_cases ( X ( gamma ( L + 2 ) ) - X ( gamma ( L + 1 ) ) ) <;> cases abs_cases ( X ( gamma ( L + 1 ) ) - X ( gamma 1 ) ) <;> linarith
end TDudley
