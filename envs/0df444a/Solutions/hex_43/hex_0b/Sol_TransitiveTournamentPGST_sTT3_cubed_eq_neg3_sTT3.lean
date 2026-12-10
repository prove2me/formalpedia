-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT3_cubed_eq_neg3_sTT3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:20:54.289586+00:00
-- url     : https://prove2.me/submissions/b464ff6b-558e-446a-9df4-8205e6447708

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution :
    ∀ i j : Fin 3, matMul3 (matMul3 sTT3 sTT3) sTT3 i j = -3 * sTT3 i j := by
  decide
