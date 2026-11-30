-- Prove2me | solution 1 for packing_halfBalls_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:23.291987+00:00
-- url     : https://prove2.me/submissions/84be0742-ad19-4ada-9282-e352c04409f4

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
import Theorems.hex_96.hex_71.Thm_closedBall_half_disjoint

set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution {E : Type*} [PseudoMetricSpace E]
    {t : Finset E} {eps : ℝ} {s : Set E}
    (heps : 0 ≤ eps) (hpacking : IsPacking t eps s) :
    (t : Set E).PairwiseDisjoint (fun x => Metric.closedBall x (eps / 2)) := by
  intro x hx y hy hxy
  have hsep := hpacking.2 hx hy hxy
  exact closedBall_half_disjoint heps hsep
