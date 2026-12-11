-- Prove2me | solution 1 for QuantumEcology.T11_isotropic_lyapunov_cross_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:15:50.264133+00:00
-- url     : https://prove2.me/submissions/c7a30bdd-b05d-4bb6-a1f6-7ac6182d8962

theorem solution (tr_cross : Int) :
    tr_cross + (-tr_cross) = 0 := by
  omega
