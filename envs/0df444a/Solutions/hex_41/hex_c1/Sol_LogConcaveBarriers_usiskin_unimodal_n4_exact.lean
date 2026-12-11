-- Prove2me | solution 1 for LogConcaveBarriers.usiskin_unimodal_n4_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:42:21.529882+00:00
-- url     : https://prove2.me/submissions/1f2fc4de-102f-493e-8bcc-0d70f2c7d048

theorem solution (a b : Int) :
    a * (b - a) - a * (2 * a - b) = a * (2 * b - 3 * a) := by
  simp only [Int.mul_sub]
  have h1 : a * (2 * b) = 2 * (a * b) := by ac_rfl
  have h2 : a * (3 * a) = 3 * (a * a) := by ac_rfl
  have h3 : a * (2 * a) = 2 * (a * a) := by ac_rfl
  rw [h1, h2, h3]
  omega
