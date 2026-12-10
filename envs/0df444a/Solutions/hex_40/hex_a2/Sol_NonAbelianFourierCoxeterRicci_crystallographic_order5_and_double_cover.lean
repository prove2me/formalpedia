-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.crystallographic_order5_and_double_cover
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:05:11.017458+00:00
-- url     : https://prove2.me/submissions/133b9036-2684-46b1-b635-2886a60f7568

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m n : Nat) (hm : 5 ≤ m) (hn : 3 ≤ n) :
    (2 ^ 2 < m ∧ 2 ^ 2 < 2 * n) ∧
    (3 ≤ 2 ^ 2 ∧ 4 ≤ 2 ^ 2 ∧ 2 ^ 2 < 2 * 3 ∧ 2 ^ 2 < 2 * 4) ∧
    (8 ≤ 2 ^ 4 ∧ 2 ^ 4 < 24 ∧ 2 ^ 4 < 48 ∧ 2 ^ 4 < 120) := by
  refine ⟨⟨by omega, by omega⟩, by decide, by decide⟩
