-- Prove2me | solution 1 for HadamardRenyiCore.sq_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:35:48.699361+00:00
-- url     : https://prove2.me/submissions/691ddcc4-12d9-4292-ae47-cb637d3262cc

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a * a) * (b * b) = (a * b) * (a * b) := mul_swap_mid a a b b
