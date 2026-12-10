-- Prove2me | solution 1 for TransitiveTournamentPGST.cMinus3_commutes_sTT3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:20:42.911792+00:00
-- url     : https://prove2.me/submissions/516d68b6-d07b-4f08-9362-b904c25d9588

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution :
    ∀ i j : Fin 3, matMul3 (matMul3 cMinus3T sTT3) cMinus3 i j = sTT3 i j := by
  decide
