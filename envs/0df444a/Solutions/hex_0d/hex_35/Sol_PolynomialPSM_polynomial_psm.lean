-- Prove2me | solution 1 for PolynomialPSM.polynomial_psm
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:35:25.972048+00:00
-- url     : https://prove2.me/submissions/a5e99076-930e-42a6-860d-0db643432858

import Theorems.hex_1d.hex_a1.Thm_PolynomialPSM_compose_one_sided
import Theorems.hex_d1.hex_98.Thm_PolynomialPSM_perfect_compiler
import Theorems.hex_4d.hex_b1.Thm_PolynomialPSM_one_sided_compiler
import Theorems.hex_d0.hex_cd.Thm_PolynomialPSM_quadratic_xor_pir
import Theorems.hex_86.hex_bd.Thm_PolynomialPSM_distance_entropy_gap

open PolynomialPSM

theorem solution : HasPolynomialPSM :=
  compose_one_sided (one_sided_compiler quadratic_xor_pir distance_entropy_gap) perfect_compiler
