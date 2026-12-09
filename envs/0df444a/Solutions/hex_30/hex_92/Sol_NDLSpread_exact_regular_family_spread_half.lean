-- Prove2me | solution 1 for NDLSpread.exact_regular_family_spread_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:16:33.117041+00:00
-- url     : https://prove2.me/submissions/1c2bb0e7-b0b9-4504-b623-cbb249eda49a

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem solution (m : Int) :
    3 * m + (m + 1) - 1 = 4 * m ∧
    2 * (m + 1) + 2 * m - 2 = 4 * m ∧
    2 * ((5 * m + 1) - (3 * m + 1)) = 4 * m ∧
    3 * (4 * m) - 2 * (m - 1) - 2 * m = (5 * m + 1) + (3 * m + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
