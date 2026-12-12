-- Prove2me | Definitions.hex_30.hex_e3.Def_V2T67_RamareBoundDef
-- name    : V2T67_RamareBoundDef
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T09:54:06.67838+00:00
-- url     : https://prove2.me/theorems/30e32a1f-bbf4-5f75-aab7-51d10fd7a8f0
-- title:
--   V2T67_RamareBoundDef
-- statement:
--   Ramare bound class

import Mathlib

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

/-- O. Ramaré, Acta Arith. 157 (2013), Cor. 1.4, as cited in [H, (2.21)]:
`|∑_{n ≤ x} μ(n)/n| ≤ 0.03/log x` for `x ≥ 11815`. -/
def RamareBound : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x

end TernaryGoldbach


