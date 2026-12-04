-- Prove2me | solution 1 for genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:22:44.407158+00:00
-- url     : https://prove2.me/submissions/19f72058-5476-4923-938c-8066e7080d6e

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

private theorem positiveNNRealLeftFilterNeBot (t : NNReal) (ht : 0 < t) :
    (nhdsWithin t (Iio t)).NeBot := by
  have htm : Tendsto Real.toNNReal (nhdsWithin (t:ℝ) (Iio (t:ℝ))) (nhdsWithin t (Iio t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio (t:ℝ))] with u hu
      by_cases h : 0 ≤ u
      · exact (Real.toNNReal_lt_iff_lt_coe h).2 hu
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h)]
        exact ht
  letI : (nhdsWithin (t:ℝ) (Iio (t:ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact htm.neBot

theorem solution
    (f ell : NNReal → ℝ)
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (ell t)))
    (t : NNReal) (ht : 0 < t) :
    Tendsto ell (nhdsWithin t (Iio t)) (nhds (ell t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hHalf : 0 < ε/2 := half_pos hε
  have hNear := Metric.tendsto_nhds.mp (hLeft t ht) (ε/2) hHalf
  obtain ⟨W,hW,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hW
  have hEv : ∀ᶠ u in nhdsWithin t (Iio t), u ∈ Metric.ball t δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)
  have hPos : ∀ᶠ u in nhdsWithin t (Iio t), 0 < u :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  filter_upwards [hEv,hPos,self_mem_nhdsWithin (s := Iio t)] with u hu hu₀ hut
  have hNearU : ∀ᶠ s in nhdsWithin u (Iio u), f s ∈ Metric.closedBall (ell t) (ε/2) := by
    have hEu : ∀ᶠ s in nhdsWithin u (Iio u), s ∈ Metric.ball t δ :=
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hu)
    filter_upwards [hEu,self_mem_nhdsWithin (s := Iio u)] with s hs hsU
    exact Metric.mem_closedBall.mpr (le_of_lt (show dist (f s) (ell t) < ε/2 from
      hSub ⟨hBall hs,(show s < u from hsU).trans (show u < t from hut)⟩))
  haveI := positiveNNRealLeftFilterNeBot u hu₀
  have hc : ell u ∈ Metric.closedBall (ell t) (ε/2) :=
    Metric.isClosed_closedBall.mem_of_tendsto (hLeft u hu₀) hNearU
  exact (Metric.mem_closedBall.mp hc).trans_lt (half_lt_self hε)
