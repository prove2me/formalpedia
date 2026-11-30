-- Prove2me | solution 1 for MetricGeometry.alexandrovAngle_eq_zero_trans_segment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-31T02:09:59.98041+00:00
-- url     : https://prove2.me/submissions/632ce5b5-c3a2-4c50-aead-b193188ebe22

import Definitions.hex_fc.hex_42.Def_metric_alexandrov_angle
import Theorems.hex_d7.hex_3c.Thm_MetricGeometry_alexandrovAngle_triangle_segment
import Theorems.hex_b5.hex_f3.Thm_MetricGeometry_alexandrovAngle_comm
import Theorems.hex_b9.hex_85.Thm_MetricGeometry_alexandrovAngle_mem_Icc

open MetricGeometry

theorem solution {X : Type*} [PseudoMetricSpace X] (p y y' y'' : X)
    (g g' g'' : ℝ → X)
    (hg : IsGeodesicSegment g p y) (hg' : IsGeodesicSegment g' p y')
    (hg'' : IsGeodesicSegment g'' p y'')
    (hy : dist p y ≠ 0) (hy' : dist p y' ≠ 0) (hy'' : dist p y'' ≠ 0)
    (h1 : alexandrovAngle p g g' = 0) (h2 : alexandrovAngle p g' g'' = 0) :
    alexandrovAngle p g g'' = 0 := by
  have htri := MetricGeometry.alexandrovAngle_triangle_segment p y' y y'' g' g g''
    hg' hg hg'' hy' hy hy''
  rw [MetricGeometry.alexandrovAngle_comm p g' g] at htri
  have hle : alexandrovAngle p g g'' ≤ 0 := by rw [h1, h2] at htri; linarith
  exact le_antisymm hle (MetricGeometry.alexandrovAngle_mem_Icc p g g'').1
