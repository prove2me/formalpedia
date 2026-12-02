-- Prove2me | solution 1 for ConsiderThenChoose.card_le_two_pow_N
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T12:36:03.971996+00:00
-- url     : https://prove2.me/submissions/08895b13-cb5d-46c4-befa-0c868a533e8e

import Theorems.hex_33.hex_04.Thm_ConsiderThenChoose_theorem_1

open ConsiderThenChoose

theorem solution {N K : ℕ} (C : Fin K → Finset (Fin N)) :
    (stateSpace C).ncard ≤ 2 ^ N :=
  le_trans (ConsiderThenChoose.theorem_1.1 N K C) (min_le_left _ _)
