-- Prove2me | solution 1 for MitoAtpModulationCert.exact_finite_difference_arrhenius_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:59:19.358882+00:00
-- url     : https://prove2.me/submissions/a98e5ae3-25ef-4827-97d7-12c5436dc6be

theorem solution (Ea kBT L T dT : Int)
    (hArr : Ea * dT = L * kBT * (T + dT)) :
    (Ea - L * kBT) * dT = L * kBT * T := by
  rw [Int.sub_mul, Int.mul_add] at *
  omega
