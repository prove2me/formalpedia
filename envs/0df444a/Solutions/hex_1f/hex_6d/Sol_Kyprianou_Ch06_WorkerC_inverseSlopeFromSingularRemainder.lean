-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseSlopeFromSingularRemainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:39:42.546335+00:00
-- url     : https://prove2.me/submissions/6e9b2af7-274e-4719-a8dd-bb5f90482393

import Theorems.hex_89.hex_99.Thm_Kyprianou_Ch06_WorkerC_singularMeasureRightIntervalSlope
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A monotone inverse with a finite singular remainder has right slope
equal to its linear occupation coefficient at almost every interior level. -/
theorem solution (R : NNReal → NNReal) (H a : NNReal)
    (mu : Measure Real) [IsFiniteMeasure mu]
    (hs : mu ⟂ₘ (volume : Measure Real))
    (hR : MonotoneOn R (Icc 0 H))
    (hMass : ∀ u v : NNReal, u ≤ v → v ≤ H →
      (mu (Ioc (u : Real) (v : Real))).toReal =
        (R v : Real)-(R u : Real)-(a : Real)*((v : Real)-(u : Real))) :
    ∀ᵐ x ∂(volume : Measure Real), 0 < x → x < (H : Real) →
      Tendsto (fun h : Real =>
        ((R (x+h).toNNReal : Real)-(R x.toNNReal : Real))/h)
        (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
  filter_upwards [Kyprianou.Ch06.WorkerC.singularMeasureRightIntervalSlope mu hs] with x hx
  intro hx0 hxH
  have he : Tendsto (fun h : Real => (a : Real) + (mu (Ioc x (x+h))).toReal/h)
      (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
    simpa using tendsto_const_nhds.add hx
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxH)] with h hh
  have hh0 : 0 < h := hh.1
  have hhH : x+h ≤ (H : Real) := by linarith [hh.2]
  have hx' : 0 ≤ x+h := by linarith
  have hm := hMass x.toNNReal (x+h).toNNReal
    (Real.toNNReal_le_toNNReal (by linarith)) (Real.toNNReal_le_iff_le_coe.mpr hhH)
  rw [Real.coe_toNNReal _ hx0.le,Real.coe_toNNReal _ hx'] at hm
  rw [hm]
  field_simp
  ring
