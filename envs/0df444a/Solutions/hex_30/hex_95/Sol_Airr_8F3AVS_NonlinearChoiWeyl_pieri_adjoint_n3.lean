-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:37:27.045871+00:00
-- url     : https://prove2.me/submissions/774335b1-a812-4b89-a687-970e8a3d6f5a

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (x y z : Int) :
    (x + y + z) * (x * y + x * z + y * z) - x * y * z =
      x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + x * z ^ 2 + y ^ 2 * z + y * z ^ 2 + 2 * x * y * z := by
  grind
