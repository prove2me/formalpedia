-- Prove2me | solution 1 for CliffordSchurWeyl.thm32_n3_so8_superhaar_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:35:22.707676+00:00
-- url     : https://prove2.me/submissions/03644fe3-9a78-42cf-a9fd-e8c156b70610

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution :
    (7^6 = 117649) ∧
    ((64 * (794656 - 198865) - 4 * 63 * 117649) * 12005 = 229 * (63 * 60 * 117649)) ∧
    ((40 * (794656 - 3 * 363848 + 2 * 198865) - 4 * 42 * 117649) * 147 = -13 * (1512 * 117649)) ∧
    ((25 * 229 * 147 + 8 * (-13) * 12005) * 21609 = -151 * (33 * 12005 * 147)) := by
  decide
