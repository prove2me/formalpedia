-- Prove2me | solution 1 for Conway99Terwilliger.involution_p0_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:22:32.24694+00:00
-- url     : https://prove2.me/submissions/18b7ed1f-5045-46c0-be5b-ccef59b6c22c

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution (q f : Nat)
    (hf : f = 1 + 2 * q)
    (hq : 2 * q ≤ 7) :
    f ≤ 7 := by omega
