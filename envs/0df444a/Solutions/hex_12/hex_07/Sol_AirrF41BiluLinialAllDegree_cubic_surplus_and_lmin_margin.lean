-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.cubic_surplus_and_lmin_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:15:26.373683+00:00
-- url     : https://prove2.me/submissions/ab493437-c7ac-4183-b9b3-a34c15da3cb2

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (m : Nat) (hm : m ≥ 3) :
    2 ^ (m + 2) ≥ 32 ∧ 8 > 4 := by
  have hpow : 2 ^ 5 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h32 : 2 ^ 5 = 32 := rfl
  exact ⟨by omega, by omega⟩
