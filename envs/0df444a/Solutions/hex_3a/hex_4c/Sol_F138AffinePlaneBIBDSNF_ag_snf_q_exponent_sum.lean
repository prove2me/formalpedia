-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.ag_snf_q_exponent_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:29:26.651169+00:00
-- url     : https://prove2.me/submissions/77660692-7402-4f5c-a1bb-0ee1cf69af72

theorem solution (q : Int) :
    1 + 2 * (q * q - q - 2) + 3 * q = 2 * (q * q) + q - 3 := by
  omega
