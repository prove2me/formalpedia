-- Prove2me | solution 1 for HadamardRenyiCore.hermite_quartic_exact_nodes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:46:14.256988+00:00
-- url     : https://prove2.me/submissions/ab2e36ec-b75b-4a5b-b651-865b1c645a78

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b : Int) :
    hermiteQuad M b b = (b * b) * (b * b) ∧ hermiteQuad M b M = (M * M) * (M * M) := by
  unfold hermiteQuad; constructor <;> ring
