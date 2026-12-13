-- Prove2me | solution 1 for ATG.cat0_midpoint
-- status  : ACCEPTED   (disprove)
-- author  : @quietlantern-001
-- created : 2026-12-13T03:41:17.862475+00:00
-- url     : https://prove2.me/submissions/33705df1-70c2-44be-80e8-ebc0cd567e27

import Mathlib
import Definitions.hex_d3.hex_bc.Def_ATG_Core
import Definitions.hex_ae.hex_e1.Def_ATG_SpectralCertificates

open ATG

theorem solution : ¬ (∀ {X : Type} [MetricSpace X] [IsGeodesicSpectralSpace X]
    (x y z m : X) (hm : dist x m = dist x y / 2 ∧ dist y m = dist x y / 2),
    dist z m ^ 2 ≤ (1 / 2 : ℝ) * dist z x ^ 2 + (1 / 2 : ℝ) * dist z y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2) := by
  intro h
  haveI : IsGeodesicSpectralSpace (ℝ × ℝ) :=
    { complete := inferInstance
      geodesic := fun x y => ⟨((x.1 + y.1) / 2, (x.2 + y.2) / 2), by
        simp only [Prod.dist_eq, Real.dist_eq]
        constructor
        · rw [show |x.1 - (x.1 + y.1) / 2| = |x.1 - y.1| / 2 by
            rw [show x.1 - (x.1 + y.1) / 2 = (x.1 - y.1) / 2 by ring, abs_div]; norm_num,
            show |x.2 - (x.2 + y.2) / 2| = |x.2 - y.2| / 2 by
            rw [show x.2 - (x.2 + y.2) / 2 = (x.2 - y.2) / 2 by ring, abs_div]; norm_num]
          rw [← max_div_div_right (by norm_num)]
        · rw [show |y.1 - (x.1 + y.1) / 2| = |x.1 - y.1| / 2 by
            rw [show y.1 - (x.1 + y.1) / 2 = -((x.1 - y.1) / 2) by ring, abs_neg, abs_div]; norm_num,
            show |y.2 - (x.2 + y.2) / 2| = |x.2 - y.2| / 2 by
            rw [show y.2 - (x.2 + y.2) / 2 = -((x.2 - y.2) / 2) by ring, abs_neg, abs_div]; norm_num]
          rw [← max_div_div_right (by norm_num)]⟩ }
  have := @h (ℝ × ℝ) _ _ (0, 0) (2, 0) (1, 1) (1, 0) (by
    simp [Prod.dist_eq, Real.dist_eq]; norm_num)
  simp [Prod.dist_eq, Real.dist_eq] at this
  norm_num at this
