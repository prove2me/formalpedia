-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.high_girth_completion_invariants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:16:33.058425+00:00
-- url     : https://prove2.me/submissions/ba472ebb-442c-4fe2-83a2-b6087af67a2e

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (m M : Nat) (hm : m ≥ 3) :
    (2 * m - 1) + 2 > m ∧ (2 * M) % 2 = 0 := by
  exact ⟨by omega, by omega⟩
