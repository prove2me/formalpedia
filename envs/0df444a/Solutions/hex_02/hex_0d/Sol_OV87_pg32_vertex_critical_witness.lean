-- Prove2me | solution 1 for OV87.pg32_vertex_critical_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:31:02.304401+00:00
-- url     : https://prove2.me/submissions/6a190e58-c7e0-4c72-8875-25060eb43bdf

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    ((coverMask incMask [4, 8, 12] ||| maskBit [0, 2]) == full15) = true ∧
    (((coverMask incMask [0, 2] ||| maskBit [4, 8, 12]) &&& full15Minus0) == full15Minus0) = true := by
  decide
