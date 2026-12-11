-- Prove2me | solution 2 for QuantumSchrijver.thm_q3_f3_schur_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:48:33.649083+00:00
-- url     : https://prove2.me/submissions/b26bdb7f-127b-48fa-9d8f-86fa13a17fbe

import Theorems.hex_ca.hex_fc.Thm_QuantumSchrijver_thm_schur_deg3

open QuantumSchrijver

theorem solution (a b c S : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = S) :
    S * (S * S) - S * (a * b + b * c + c * a) ≤
      3 * (S * (S * S) - 3 * (S * (a * b + b * c + c * a)) + 6 * (a * (b * c))) := by
  have hsch := thm_schur_deg3 a b c S ha hb hc hsum
  omega
