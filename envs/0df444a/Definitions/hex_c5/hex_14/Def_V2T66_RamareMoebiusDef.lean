-- Prove2me | Definitions.hex_c5.hex_14.Def_V2T66_RamareMoebiusDef
-- name    : V2T66_RamareMoebiusDef
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:33:47.58845+00:00
-- url     : https://prove2.me/theorems/c514a116-9999-589a-9b8d-10fe5665741c
-- title:
--   V2T66_RamareMoebiusDef
-- statement:
--   RamareMoebius class (republished copy).

import Mathlib

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

/-- O. Ramaré, Acta Arith. 157 (2013), Cor. 1.4, as cited in [H, (2.21)]:
`|∑_{n ≤ x} μ(n)/n| ≤ 0.03/log x` for `x ≥ 11815`. -/
def RamareMoebius : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x

end TernaryGoldbach


