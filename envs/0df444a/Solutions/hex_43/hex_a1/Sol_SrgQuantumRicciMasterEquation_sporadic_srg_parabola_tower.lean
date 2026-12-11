-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.sporadic_srg_parabola_tower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:57:56.397217+00:00
-- url     : https://prove2.me/submissions/9e5854f3-e259-4716-892a-799af50f2491

theorem solution :
    let sat (v k lam mu : Int) := (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v > 4 * mu
    sat 27 16 10 8 ∧
    sat 112 30 2 10 ∧
    sat 275 112 30 56 ∧
    sat 1782 416 100 96 ∧
    sat 2300 891 378 324 ∧
    sat 3510 693 180 126 := by
  decide
