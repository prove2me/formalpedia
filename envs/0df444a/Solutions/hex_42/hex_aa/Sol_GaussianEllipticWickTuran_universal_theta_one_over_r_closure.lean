-- Prove2me | solution 1 for GaussianEllipticWickTuran.universal_theta_one_over_r_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:00:21.431476+00:00
-- url     : https://prove2.me/submissions/87589d3d-9525-4564-9c5c-20e676951b5d

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (PhiN D cN r : Int)
    (h : 2 * cN * D ≤ (D - PhiN) * r * D) :
    PhiN * r * D ≤ D * r * D - 2 * cN * D := by
  have h1 : (D - PhiN) * r * D = D * r * D - PhiN * r * D := by
    rw [Int.sub_mul, Int.sub_mul]
  omega
