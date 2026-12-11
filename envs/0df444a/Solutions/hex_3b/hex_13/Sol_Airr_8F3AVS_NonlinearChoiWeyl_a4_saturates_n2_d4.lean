-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.a4_saturates_n2_d4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:40:48.726896+00:00
-- url     : https://prove2.me/submissions/0fdbbd01-3102-4e76-8666-10a47d7a07ff

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    A4_list.foldl (fun acc q => acc + (a4_s2 q) * (a4_s2 q)) 0 = 12 := by decide
