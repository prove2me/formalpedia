-- Prove2me | solution 1 for QuantumIonChannels.T23_E_equals_W_quench_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:20:12.86389+00:00
-- url     : https://prove2.me/submissions/d69c19df-f6df-46a1-861d-074e63532ad7

theorem solution (A y : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    4 * y < 4 * (A + y) := by
  omega
