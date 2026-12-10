-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_sharp_wall_curvature_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:01:00.933328+00:00
-- url     : https://prove2.me/submissions/32172f66-0183-4767-871c-d62745aa3b10

import Theorems.hex_14.hex_b4.Thm_FiniteFreeOttoVillani_jacobi_wall_core

open FiniteFreeOttoVillani

theorem solution (p q s c : Int) :
    (p * p * (c * c) + q * q * (s * s)) * (s * s + c * c)
      - ((p + q) * (p + q)) * ((s * s) * (c * c))
      = (p * (c * c) - q * (s * s)) * (p * (c * c) - q * (s * s)) :=
  jacobi_wall_core p q (s * s) (c * c)
