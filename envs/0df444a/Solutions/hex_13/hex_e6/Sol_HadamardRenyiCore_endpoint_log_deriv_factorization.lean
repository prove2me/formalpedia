-- Prove2me | solution 1 for HadamardRenyiCore.endpoint_log_deriv_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:11.734711+00:00
-- url     : https://prove2.me/submissions/87ed6d45-c6d4-4352-a6b9-0c782a0a98b3

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s a : Int) :
    a * (s - 1) * s * (s - 1) - (s + 1) * s * (s - 1) - (s - 2) * (s + 1) * (s - 1) =
      ((s - 1) * (s - 1)) * ((a - 2) * s - 2) := by ring
