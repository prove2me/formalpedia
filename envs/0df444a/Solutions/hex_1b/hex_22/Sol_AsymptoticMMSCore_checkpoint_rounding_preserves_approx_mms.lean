-- Prove2me | solution 1 for AsymptoticMMSCore.checkpoint_rounding_preserves_approx_mms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:47:33.733463+00:00
-- url     : https://prove2.me/submissions/ee7bdee7-e7e0-4a25-83f5-0d4b295f4630

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution (D E mu v c step : Int)
    (hD : 0 ≤ D) (hv : mu ≤ v) (hround : v - step ≤ c) (hstep : D * step ≤ E * mu) :
    (D - E) * mu ≤ D * c := by
  have h1 : D * (v - step) ≤ D * c := Int.mul_le_mul_of_nonneg_left hround hD
  have h2 : D * mu ≤ D * v := Int.mul_le_mul_of_nonneg_left hv hD
  rw [Int.mul_sub] at h1
  rw [Int.sub_mul]
  omega
