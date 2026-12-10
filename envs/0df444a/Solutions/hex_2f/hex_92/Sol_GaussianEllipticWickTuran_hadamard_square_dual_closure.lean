-- Prove2me | solution 1 for GaussianEllipticWickTuran.hadamard_square_dual_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:05:12.467086+00:00
-- url     : https://prove2.me/submissions/492fc712-743b-4ed9-bf12-2624584c5676

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (normA_sq s_plus normB_sq edge_B_sq : Int)
    (heq : normA_sq = edge_B_sq)
    (hcs : normA_sq * normA_sq ≤ s_plus * normB_sq) :
    edge_B_sq * normA_sq ≤ s_plus * normB_sq := by
  rw [← heq]
  exact hcs
