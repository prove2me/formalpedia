-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.s4_proj_3design_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:41:17.086086+00:00
-- url     : https://prove2.me/submissions/bda44062-4e3e-4ac4-8665-5e9134738f7a

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    s4CharSum 0 = 24 ∧ s4CharSum 1 = 0 ∧ s4CharSum 2 = 0 ∧
    s4CharSum 3 = 0 ∧ s4CharSum 4 = 24 := by decide
