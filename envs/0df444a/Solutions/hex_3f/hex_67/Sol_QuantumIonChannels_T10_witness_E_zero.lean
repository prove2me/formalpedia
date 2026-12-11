-- Prove2me | solution 1 for QuantumIonChannels.T10_witness_E_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:16:54.196239+00:00
-- url     : https://prove2.me/submissions/ab905cd6-be70-4ff8-961c-245327994054

theorem solution (W2 : Int) :
    16 * (3 * W2 - W2) = 2 * (4 * W2) * 4 := by
  omega
