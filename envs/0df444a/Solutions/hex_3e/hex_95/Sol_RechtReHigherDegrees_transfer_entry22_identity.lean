-- Prove2me | solution 1 for RechtReHigherDegrees.transfer_entry22_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:38.247899+00:00
-- url     : https://prove2.me/submissions/9429915a-ecf8-4b95-8732-6d4841734383

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam : Int) :
    n * (n - lam) - (lam - 1) * (n - 2) = (n - 1) * (n + 2 - 2 * lam) := by ring
