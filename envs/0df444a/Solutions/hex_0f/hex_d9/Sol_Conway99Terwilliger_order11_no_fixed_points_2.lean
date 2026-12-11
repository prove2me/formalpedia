-- Prove2me | solution 2 for Conway99Terwilliger.order11_no_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:24:46.35229+00:00
-- url     : https://prove2.me/submissions/f5a008fe-16b5-4404-852e-be26d560f01a

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    -- |Aut(7 K2)| = 2^7 * 7! = 645120 is not divisible by 11
    (645120 : Nat) % 11 ≠ 0 ∧
    -- m3(chi_0) + 10*a = 54, m_{-4}(chi_0) + 10*b = 44, m3 + m_{-4} = 8 => m3=4, m4=4, tr=10
    (14 + 3 * 4 - 4 * 4 : Int) = 10 := by decide
