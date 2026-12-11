-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_master_constant_mode_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:54:45.16704+00:00
-- url     : https://prove2.me/submissions/c218adec-a2ef-416b-863d-8b30ced8f95b

theorem solution (v k lam mu : Int) :
    let f_lam_4mu := (2 * k + lam) * mu - 4 * k + 4 * mu
    let k_cJ_4mu_v := v * (2 * k * mu - 4 * k) + 4 * mu * (v - 1)
    v * f_lam_4mu - k_cJ_4mu_v = (lam * v + 4) * mu := by
  dsimp only
  grind
