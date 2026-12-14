-- Prove2me | solution 1 for TCS7167PackedSubsetSum.candidate_fp
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:20:10.270302+00:00
-- url     : https://prove2.me/submissions/54c01de9-4da8-4ea2-b2f3-dcaf69cf1923

import Theorems.hex_33.hex_e2.Thm_TCS7167Packing_machine_transfer
import Theorems.hex_6c.hex_6c.Thm_TCS7167Packing_format_stackfp

theorem solution : Atlas500.B.FP TCS7167PackedSubsetSum.candidate :=
  TCS7167Packing.machine_transfer TCS7167Packing.format_stackfp
