-- Prove2me | solution 2 for QuantumIonChannels.T31_hopf_threshold_exceeds_saddle_node
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:22:16.823302+00:00
-- url     : https://prove2.me/submissions/83ac07f0-809d-43a3-95be-9541d8504779

theorem solution (lam_n tau_n D : Int) (_htau : tau_n > 0) (hD : D > 0) :
    lam_n * tau_n < lam_n * tau_n + D := by
  omega
