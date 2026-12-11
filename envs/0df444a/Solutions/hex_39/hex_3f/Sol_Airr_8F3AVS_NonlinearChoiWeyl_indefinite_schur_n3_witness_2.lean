-- Prove2me | solution 2 for Airr_8F3AVS.NonlinearChoiWeyl.indefinite_schur_n3_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:42:24.19706+00:00
-- url     : https://prove2.me/submissions/2503326b-6bd8-4a32-8e69-0dfba2c8b7a5

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
import Theorems.hex_9f.hex_18.Thm_Airr_8F3AVS_NonlinearChoiWeyl_int_sq_nonneg

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    (4 + (-3) + (-3) + (-3) + 4 + (-3) + (-3) + (-3) + 4 : Int) = -6 ∧
    ∀ x y : Int, 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) ∧
      4 * x * x - 6 * x * y + 4 * y * y ≥ 0 := by
  refine ⟨by decide, fun x y => ?_⟩
  have hident : 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) := by grind
  have h1 := int_sq_nonneg (4 * x - 3 * y)
  have h2 := int_sq_nonneg y
  exact ⟨hident, by omega⟩
