-- Prove2me | solution 1 for QuaternionicChiralZeno.thm12_chiral_magic_ray_and_diode_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:55:15.968629+00:00
-- url     : https://prove2.me/submissions/960d8af2-da2e-4222-a029-45bbad542f26

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution :
    let gx : Int := 9 * 120; let gy : Int := 4 * 120; let gz : Int := 1 * 120
    let hx : Int := 80 * 12; let hy : Int := 45 * 12; let hz : Int := 144 * 12
    ((4 - 1 : Int) * (4 - 1) * 80 * 80 / (4 * 1) = 120 * 120) ∧
    ((1 - 9 : Int) * (1 - 9) * 45 * 45 / (1 * 9) = 120 * 120) ∧
    ((9 - 4 : Int) * (9 - 4) * 144 * 144 / (9 * 4) = 120 * 120) ∧
    pauliMooreDet gx gy gz hx hy hz 0 > 0 ∧
    pauliMooreDet gx gy gz (-hx) (-hy) (-hz) 0 < 0 := by
  decide
