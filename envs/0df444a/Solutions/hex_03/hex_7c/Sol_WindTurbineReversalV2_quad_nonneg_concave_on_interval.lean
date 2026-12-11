-- Prove2me | solution 1 for WindTurbineReversalV2.quad_nonneg_concave_on_interval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:11:13.885355+00:00
-- url     : https://prove2.me/submissions/8054b2d3-b4d9-4b7e-b49e-4c13c158b517

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Mathlib.Tactic

open WindTurbineReversalV2

theorem solution (A B C u0 u1 v : Int) (hA : A ≤ 0) (hu : u0 < u1) (hv1 : u0 ≤ v) (hv2 : v ≤ u1)
    (hf0 : 0 ≤ A * u0 * u0 + B * u0 + C)
    (hf1 : 0 ≤ A * u1 * u1 + B * u1 + C) :
    0 ≤ A * v * v + B * v + C := by
  have key : (u1 - u0) * (A * v * v + B * v + C) =
      (u1 - v) * (A * u0 * u0 + B * u0 + C) + (v - u0) * (A * u1 * u1 + B * u1 + C)
        + (u1 - u0) * (A * ((v - u0) * (v - u1))) := by ring
  have h1 : 0 ≤ (u1 - v) * (A * u0 * u0 + B * u0 + C) := mul_nonneg (by omega) hf0
  have h2 : 0 ≤ (v - u0) * (A * u1 * u1 + B * u1 + C) := mul_nonneg (by omega) hf1
  have h3 : 0 ≤ A * ((v - u0) * (v - u1)) := by
    have : (v - u0) * (v - u1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith
  have h4 : 0 ≤ (u1 - u0) * (A * ((v - u0) * (v - u1))) := mul_nonneg (by omega) h3
  have : 0 ≤ (u1 - u0) * (A * v * v + B * v + C) := by rw [key]; linarith
  exact nonneg_of_mul_nonneg_right this (by omega)
