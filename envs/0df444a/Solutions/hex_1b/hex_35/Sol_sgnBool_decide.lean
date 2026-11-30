-- Prove2me | solution 1 for sgnBool_decide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:29.178756+00:00
-- url     : https://prove2.me/submissions/c0397d10-6e03-4622-8140-2b70f2fe7139

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (x : ℝ) : sgnBool (decide (0 ≤ x)) = sgn x := by
  by_cases hx : 0 ≤ x <;> simp [sgnBool, sgn, hx]
