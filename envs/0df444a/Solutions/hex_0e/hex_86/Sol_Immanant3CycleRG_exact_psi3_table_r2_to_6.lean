-- Prove2me | solution 1 for Immanant3CycleRG.exact_psi3_table_r2_to_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:02:46.535865+00:00
-- url     : https://prove2.me/submissions/f5a07254-cb8c-4b10-9288-a2891e73b092

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    (tri 2 = 3  ∧ 3 * 2 / 3 = 2   ∧ 2 * tri 2 - 4 = 2) ∧
    (tri 3 = 6  ∧ 6 * 5 / 3 = 10  ∧ 2 * tri 3 - 4 = 8) ∧
    (tri 4 = 10 ∧ 10 * 9 / 3 = 30 ∧ 2 * tri 4 - 4 = 16) ∧
    (tri 5 = 15 ∧ 15 * 14 / 3 = 70 ∧ 2 * tri 5 - 4 = 26) ∧
    (tri 6 = 21 ∧ 21 * 20 / 3 = 140 ∧ 2 * tri 6 - 4 = 38) := by
  decide
