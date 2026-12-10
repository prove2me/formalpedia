-- Prove2me | solution 1 for F140GrassmannPolarSNF.wq_incidence_rank_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:14:51.45636+00:00
-- url     : https://prove2.me/submissions/ffe97e5f-62c8-457e-bd6e-c19b550ff3ff

import Theorems.hex_86.hex_72.Thm_F140GrassmannPolarSNF_wq_srg_multiplicity_sum

open F140GrassmannPolarSNF

theorem solution (q : Int) :
    (q * (q + 1) * (q + 1) + 2) + q * (q * q + 1) = 2 * ((q + 1) * (q * q + 1)) := by
  have h := wq_srg_multiplicity_sum q
  omega
