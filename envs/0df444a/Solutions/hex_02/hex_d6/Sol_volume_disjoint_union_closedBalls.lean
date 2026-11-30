-- Prove2me | solution 1 for volume_disjoint_union_closedBalls
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:19.023821+00:00
-- url     : https://prove2.me/submissions/342a4ccf-867c-4ca8-99ca-ebeacb496167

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
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι]
theorem _root_.solution
    {t : Finset (EuclideanSpace ℝ ι)} {eps : ℝ} (_heps : 0 ≤ eps)
    (hpwd : (t : Set (EuclideanSpace ℝ ι)).PairwiseDisjoint
        (fun x => Metric.closedBall x (eps / 2))) :
    MeasureTheory.volume (⋃ x ∈ t, Metric.closedBall x (eps / 2)) =
    ∑ x ∈ t, MeasureTheory.volume (Metric.closedBall x (eps / 2)) := by
  have hmeas : ∀ b ∈ t, MeasurableSet (Metric.closedBall b (eps / 2)) :=
    fun _ _ => measurableSet_closedBall
  exact measure_biUnion_finset hpwd hmeas
