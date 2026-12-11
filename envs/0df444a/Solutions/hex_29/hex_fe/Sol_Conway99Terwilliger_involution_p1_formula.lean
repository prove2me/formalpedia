-- Prove2me | solution 1 for Conway99Terwilliger.involution_p1_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:22:15.725716+00:00
-- url     : https://prove2.me/submissions/bad58771-519c-4215-af78-1072067ed661

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution (p0 p1 q f : Nat)
    (hk2 : p0 + p1 + 2 * q = 7)
    (hf  : f = 1 + 2 * p0 * p0 + 2 * q) :
    p1 + f = 8 + 2 * p0 * p0 - p0 := by omega
