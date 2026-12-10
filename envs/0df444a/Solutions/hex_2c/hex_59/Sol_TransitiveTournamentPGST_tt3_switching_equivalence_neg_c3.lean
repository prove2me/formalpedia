-- Prove2me | solution 1 for TransitiveTournamentPGST.tt3_switching_equivalence_neg_c3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:20:31.635643+00:00
-- url     : https://prove2.me/submissions/25c9308f-b2c2-485c-9210-bcd8d4726b03

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution :
    ∀ i j : Fin 3, gauge3 i.val * sTT i.val j.val * gauge3 j.val = - sCycle3 i.val j.val := by
  decide
