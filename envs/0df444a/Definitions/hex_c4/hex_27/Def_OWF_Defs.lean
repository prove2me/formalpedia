-- Prove2me | Definitions.hex_c4.hex_27.Def_OWF_Defs
-- name    : OWF_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-13T01:08:51.651532+00:00
-- url     : https://prove2.me/theorems/c427eada-77e4-5987-8722-2379fcba7132
-- title:
--   One-way function inversion probability (source verbatim)
-- statement:
--   Transplanted verbatim from the source: encodeInverterInput (unary input length, none separators, some b bit symbols, into List (Option Bool)) and inversionProbability (the rational counting fraction of uniform (input, coins) pairs for which the inverter returns a preimage of f(x), divided by 2^(n+coins)).
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-one-way-functions.lean

import Mathlib

namespace OneWayFunctions

/-- The inverter receives the unary input length, the function value, and its coin tape.
The separators are distinguished from both bit symbols. -/
def encodeInverterInput (input : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate input.1 (some true) ++ [none] ++ input.2.1.map some ++ [none] ++
    input.2.2.map some

/-- Success probability over an independent uniform input and uniform coin tape.
Success means that the inverter returns any preimage of the supplied value. -/
noncomputable def inversionProbability (f : List Bool → List Bool)
    (invert : ℕ × List Bool × List Bool → List Bool) (n coins : ℕ) : ℚ := by
  classical
  let successful := Finset.univ.filter (fun sample : (Fin n → Bool) × (Fin coins → Bool) =>
    let y := f (List.ofFn sample.1)
    f (invert (n, y, List.ofFn sample.2)) = y)
  exact (successful.card : ℚ) / (2 : ℚ) ^ (n + coins)

end OneWayFunctions


