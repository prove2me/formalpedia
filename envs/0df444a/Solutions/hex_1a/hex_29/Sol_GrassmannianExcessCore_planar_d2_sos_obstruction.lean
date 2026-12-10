-- Prove2me | solution 1 for GrassmannianExcessCore.planar_d2_sos_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:32:50.963005+00:00
-- url     : https://prove2.me/submissions/b957d696-b111-4e00-b08a-93b69b5b9bf4

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (s r : Int) (hs : 2 ≤ s) :
    let fourDelta := 4 * r * (s + 1 - r) - 4 * (s * (s + 1) + 2 * r - 3)
    (fourDelta = -(2 * r - (s - 1)) * (2 * r - (s - 1)) - 3 * (s - 2) * (s - 2) - 18 * (s - 2) - 11) ∧
    (fourDelta ≤ -11) := by
  dsimp only
  have hid :
      4 * r * (s + 1 - r) - 4 * (s * (s + 1) + 2 * r - 3) =
      -(2 * r - (s - 1)) * (2 * r - (s - 1)) - 3 * (s - 2) * (s - 2) - 18 * (s - 2) - 11 := by
    grind
  have hsq1 : 0 ≤ (2 * r - (s - 1)) * (2 * r - (s - 1)) := by
    by_cases h0 : 0 ≤ 2 * r - (s - 1)
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hsq2 : 0 ≤ (s - 2) * (s - 2) := Int.mul_nonneg (by omega) (by omega)
  have h1 : -(2 * r - (s - 1)) * (2 * r - (s - 1)) = -((2 * r - (s - 1)) * (2 * r - (s - 1))) := by grind
  have h2 : 3 * (s - 2) * (s - 2) = 3 * ((s - 2) * (s - 2)) := by grind
  refine ⟨hid, by omega⟩
