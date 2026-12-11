-- Prove2me | solution 2 for WindTurbineReversalV2.quad_nonneg_concave_on_interval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:24:26.176436+00:00
-- url     : https://prove2.me/submissions/676ba6d4-92cd-465f-ad8a-aa1c372286e0

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (A B C u0 u1 v : Int)
    (hA : A ≤ 0) (hu : u0 < u1) (hv1 : u0 ≤ v) (hv2 : v ≤ u1)
    (hf0 : 0 ≤ A * u0 * u0 + B * u0 + C)
    (hf1 : 0 ≤ A * u1 * u1 + B * u1 + C) :
    0 ≤ A * v * v + B * v + C := by
  have ht1 : 0 ≤ (u1 - v) * (A * u0 * u0 + B * u0 + C) := Int.mul_nonneg (by omega) hf0
  have ht2 : 0 ≤ (v - u0) * (A * u1 * u1 + B * u1 + C) := Int.mul_nonneg (by omega) hf1
  have ht3 : 0 ≤ (-A) * ((u1 - u0) * ((v - u0) * (u1 - v))) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
  have hid : (u1 - u0) * (A * v * v + B * v + C) =
      (u1 - v) * (A * u0 * u0 + B * u0 + C) +
      (v - u0) * (A * u1 * u1 + B * u1 + C) +
      (-A) * ((u1 - u0) * ((v - u0) * (u1 - v))) := by grind
  have hmul : 0 ≤ (u1 - u0) * (A * v * v + B * v + C) := by omega
  by_cases h : 0 ≤ A * v * v + B * v + C
  · exact h
  · have hneg : 0 < -(A * v * v + B * v + C) := by omega
    have hprod : 0 < (u1 - u0) * (-(A * v * v + B * v + C)) := Int.mul_pos (by omega) hneg
    have hflip : (u1 - u0) * (-(A * v * v + B * v + C)) = -((u1 - u0) * (A * v * v + B * v + C)) := by grind
    omega
