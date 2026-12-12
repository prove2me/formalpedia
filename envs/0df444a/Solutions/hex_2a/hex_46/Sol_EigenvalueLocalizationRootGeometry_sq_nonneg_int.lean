-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:03:25.316575+00:00
-- url     : https://prove2.me/submissions/f8012ab6-a107-4f72-b14a-17a5ad9f32d7

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega
