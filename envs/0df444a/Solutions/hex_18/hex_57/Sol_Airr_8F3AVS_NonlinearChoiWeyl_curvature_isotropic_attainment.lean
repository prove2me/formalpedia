-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.curvature_isotropic_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:39:47.160793+00:00
-- url     : https://prove2.me/submissions/8993a236-0088-4548-baf9-0f15778269b9

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (R : Int) :
    R * (R * R + R * R - 2 * R) = 2 * (R - 1) * (R * R) := by grind
