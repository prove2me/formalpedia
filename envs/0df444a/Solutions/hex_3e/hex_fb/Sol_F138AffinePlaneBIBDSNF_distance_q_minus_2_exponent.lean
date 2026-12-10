-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_q_minus_2_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:31:43.635949+00:00
-- url     : https://prove2.me/submissions/8ec5eece-2230-4d75-9e2d-2ba985f34629

theorem solution (q : Int) :
    (q * q - 1) + q = q * q + q - 1 := by
  omega
