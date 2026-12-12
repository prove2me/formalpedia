-- Prove2me | solution 1 for PermutohedronHallSharp.case_b_s8_ubar_and_boundary_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:32:03.410283+00:00
-- url     : https://prove2.me/submissions/fbd386d0-b9bc-4070-8c25-004bf172ac51

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution :
    (2 * kB8 1 1 = ubarB8 2) ∧
    (3 * kB8 1 2 + 3 * kB8 2 1 = ubarB8 3) ∧
    (4 * kB8 1 3 + 6 * kB8 2 2 + 4 * kB8 3 1 = ubarB8 4) ∧
    (5 * kB8 1 4 + 10 * kB8 2 3 + 10 * kB8 3 2 + 5 * kB8 4 1 = ubarB8 5) ∧
    (6 * kB8 1 5 + 15 * kB8 2 4 + 20 * kB8 3 3 + 15 * kB8 4 2 + 6 * kB8 5 1 = ubarB8 6) ∧
    (7 * kB8 1 6 + 21 * kB8 2 5 + 35 * kB8 3 4 + 35 * kB8 4 3 + 21 * kB8 5 2 + 7 * kB8 6 1 = ubarB8 7) ∧
    (8 * kB8 1 7 + 28 * kB8 2 6 + 56 * kB8 3 5 + 70 * kB8 4 4 +
      56 * kB8 5 3 + 28 * kB8 6 2 + 8 * kB8 7 1 = ubarB8 8) ∧
    (554 * 1 - ubarB8 1 ≥ 554 ∧ 554 * 2 - ubarB8 2 ≥ 554 ∧ 554 * 3 - ubarB8 3 ≥ 554 ∧
     554 * 4 - ubarB8 4 ≥ 554 ∧ 554 * 5 - ubarB8 5 ≥ 554 ∧ 554 * 6 - ubarB8 6 ≥ 554 ∧
     554 * 7 - ubarB8 7 ≥ 554 ∧ 554 * 8 - ubarB8 8 ≥ 554 ∧ 554 * 9 - ubarB8 9 ≥ 554) := by
  decide
