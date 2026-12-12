-- Prove2me | Definitions.hex_1a.hex_73.Def_V2T44_RamareMoebiusDef
-- name    : V2T44_RamareMoebiusDef
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T06:20:02.134483+00:00
-- url     : https://prove2.me/theorems/1a73b0fd-d268-510f-bafe-9d8eeb1f239f
-- title:
--   V2T44_RamareMoebiusDef
-- statement:
--   The predicate `TernaryGoldbach.RamareMoebius`: Ramare's explicit bound `|sum_{n<=x} mu(n)/n| <= 0.03/log x` for all `x >= 11815` (Acta Arith. 157 (2013), Cor. 1.4; [H, (2.21)]).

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


