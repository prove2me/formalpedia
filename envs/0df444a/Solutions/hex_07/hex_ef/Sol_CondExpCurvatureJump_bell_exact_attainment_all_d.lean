-- Prove2me | solution 1 for CondExpCurvatureJump.bell_exact_attainment_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:30:00.396244+00:00
-- url     : https://prove2.me/submissions/24e52846-5520-4a6e-9b4e-6e3872b5107b

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (d : Int) :
    let D := (d - 1) * (3 * d - 2)
    let aNum := -d * (d - 2)
    let bNum := 2 * d
    (2 * (d - 1) * (d - 1) * bNum + (d - 1) * aNum - d * D = 0) ∧
    ((d - 1) * (3 * d - 2) * aNum + d * (d - 2) * D = 0) ∧
    ((d - 1) * aNum + d * D = 2 * d * d * (d - 1)) := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩
