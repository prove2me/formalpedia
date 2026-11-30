-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_3_center_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:20:12.136816+00:00
-- url     : https://prove2.me/submissions/a145d12a-0c59-44de-848f-f4d39676df59

import Mathlib

theorem solution {X : Type} [PseudoMetricSpace X] (x y qu qv : X) (ρu ρv h : ℝ)
    (hx : dist x qv = ρu + dist qu qv) (hy : dist y qv ≤ ρv) (hρ : ρv ≤ ρu)
    (hxy : dist x y ≤ h) :
    dist qu qv ≤ dist x y ∧ dist qu qv ≤ h := by
  have htri := dist_triangle x y qv
  have h1 : dist qu qv ≤ dist x y := by linarith
  exact ⟨h1, h1.trans hxy⟩
