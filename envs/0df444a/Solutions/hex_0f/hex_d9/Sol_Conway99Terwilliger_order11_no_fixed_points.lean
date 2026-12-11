-- Prove2me | solution 1 for Conway99Terwilliger.order11_no_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:24:38.615525+00:00
-- url     : https://prove2.me/submissions/c77a10fc-4b63-4e5e-92c7-d7d5c7ec49df

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Mathlib.Tactic

open Conway99Terwilliger

theorem solution :
    (645120 : Nat) % 11 ≠ 0 ∧
    (14 + 3 * 4 - 4 * 4 : Int) = 10 := by norm_num
