-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_sharp_rfock_7_4_end_to_end
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:31:43.557076+00:00
-- url     : https://prove2.me/submissions/370e17fa-dd1d-478e-bd5f-2ba927f7ad6d

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (N D : Int) (hq : D ≤ 6 * N) :
    let P := 285 * D + 18 * N
    let S := 935 * D + 6 * N
    4 * (5 * P - S) - 7 * P = 35 * (6 * N - D) ∧
    7 * P ≤ 4 * (5 * P - S) ∧
    (4 * (5 * P - S) = 7 * P ↔ 6 * N = D) := by
  dsimp only
  refine ⟨by omega, by omega, by constructor <;> intro h <;> omega⟩
