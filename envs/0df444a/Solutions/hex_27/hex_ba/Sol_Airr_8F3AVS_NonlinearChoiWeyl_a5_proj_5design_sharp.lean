-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.a5_proj_5design_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:41:33.638546+00:00
-- url     : https://prove2.me/submissions/1a19bbbb-67a9-45e8-afe9-ef4d44da1297

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    a5CharSum 0 = ZPhi.ofInt 60 ∧
    a5CharSum 1 = ZPhi.ofInt 0 ∧
    a5CharSum 2 = ZPhi.ofInt 0 ∧
    a5CharSum 3 = ZPhi.ofInt 0 ∧
    a5CharSum 4 = ZPhi.ofInt 0 ∧
    a5CharSum 5 = ZPhi.ofInt 0 ∧
    a5CharSum 6 = ZPhi.ofInt 60 := by decide
