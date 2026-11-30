-- Prove2me | Definitions.hex_b5.hex_b3.Def_T69StrictBreakpoint
-- name    : T69StrictBreakpoint
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T10:57:12.805942+00:00
-- url     : https://prove2.me/theorems/b5b3e52b-7340-52b5-9a5c-9169a0249ecb
-- title:
--   Two affine rates with a strict exceedance threshold
-- statement:
--   For a real parameter $t$, the two rates are $t$ and $1-t$. The strict exceedance count counts how many of them are greater than a given threshold; feasibility bounds this count.
-- source:
--   TradeCatLabs research event S03:v2:20261129T205245Z:01, Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace StrictBreakpointFeasibility

def rates (t : ℝ) : Fin 2 → ℝ := fun i =>
  if i.val = 0 then t else 1 - t

noncomputable def strictExceedanceCount (t threshold : ℝ) : ℕ :=
  (if threshold < rates t 0 then 1 else 0) +
  (if threshold < rates t 1 then 1 else 0)

def feasible (t threshold : ℝ) (upperBound : ℕ) : Prop :=
  strictExceedanceCount t threshold ≤ upperBound

end StrictBreakpointFeasibility


