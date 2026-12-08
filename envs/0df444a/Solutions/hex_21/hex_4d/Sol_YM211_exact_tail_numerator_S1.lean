-- Prove2me | solution 1 for YM211.exact_tail_numerator_S1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:27:43.35062+00:00
-- url     : https://prove2.me/submissions/92b169db-7950-44a1-8a44-587ae9f92161

import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211

theorem solution :
    (3 * 1 = 3) ∧
    (15 = 9 + 6) ∧
    (9 + 24 = 30 + 3) ∧
    (15 + 12 = 3 + 24) :=
  ⟨rfl, rfl, rfl, rfl⟩
