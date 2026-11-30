-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tendstoUniqueCompletedMaximiserV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:03:25.195158+00:00
-- url     : https://prove2.me/submissions/b706692f-febc-4e72-94c3-28db6632b5cc

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Near-maximising observation epochs converge to the unique completed-graph
maximiser, even when the supremum occurs only at a left limit. -/
theorem solution (X : NNReal → Real) (e G : NNReal) (high : Real)
    (u : Nat → NNReal) (hu : ∀ n, u n ≤ e)
    (hval : Tendsto (fun n => X (u n)) atTop (𝓝 high))
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ high - eps < X v) → r = G) :
    Tendsto u atTop (𝓝 G) := by
  apply (isCompact_Icc (a := (0 : NNReal)) (b := e)).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall (fun n => ⟨zero_le, hu n⟩)
  · intro r hr hc
    apply hunique r hr.2
    intro eps heps
    have hf := (mapClusterPt_iff_frequently.mp hc) (Metric.ball r eps)
      (Metric.ball_mem_nhds r heps)
    have hv : ∀ᶠ n in atTop, high - eps < X (u n) :=
      hval.eventually (Ioi_mem_nhds (by linarith : high - eps < high))
    obtain ⟨n, hn, hnv⟩ := (hf.and_eventually hv).exists
    refine ⟨u n, hu n, ?_, hnv⟩
    simpa only [Metric.mem_ball, NNReal.dist_eq, Real.dist_eq] using hn
