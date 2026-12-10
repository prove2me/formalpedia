-- Prove2me | solution 1 for MitoUscDressedThermoCert.exact_interaction_diamagnetic_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:37:06.265177+00:00
-- url     : https://prove2.me/submissions/d284ab5a-c60d-48b3-8507-72eb7c360c0e

theorem solution (nu_p nu_m w0 : Int) :
    (nu_p + nu_m) - (2 * w0 + (nu_p + nu_m - 2 * w0)) = 0 := by
  omega
