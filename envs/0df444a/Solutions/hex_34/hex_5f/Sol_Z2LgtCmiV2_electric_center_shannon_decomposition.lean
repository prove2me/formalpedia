-- Prove2me | solution 1 for Z2LgtCmiV2.electric_center_shannon_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:08:50.190145+00:00
-- url     : https://prove2.me/submissions/dcce3067-d07a-401f-9c4e-d732ca046947

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution
    (sTotal sCenter sQuantum : Int)
    (hDec : sTotal = sCenter + sQuantum) (hc : sCenter ≥ 0) (hq : sQuantum ≥ 0) :
    sTotal ≥ sCenter ∧ sTotal ≥ sQuantum := by
  omega
