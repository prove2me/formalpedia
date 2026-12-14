-- Prove2me | Definitions.hex_df.hex_2b.Def_ArithmeticKakeya_Defs
-- name    : ArithmeticKakeya_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T17:51:52.199469+00:00
-- url     : https://prove2.me/theorems/df2b733f-2024-5005-bcff-4f6b7fad83e0
-- title:
--   Shannon entropy of a finite weighted sample (source verbatim)
-- statement:
--   Transplanted verbatim from the source: entropy weight output, the Shannon entropy of the real-valued output of a finite weighted sample, computed as -sum over distinct output values z of mass(z)*log mass(z), where mass(z) aggregates the weights of indices with output equal to z.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/aist-arithmetic-kakeya-conjecture.lean

import Mathlib

namespace ArithmeticKakeya

open scoped BigOperators Classical

/-- Shannon entropy of the real-valued output of a finite weighted sample. -/
noncomputable def entropy {n : ℕ} (weight output : Fin n → ℝ) : ℝ :=
  -∑ z ∈ Finset.univ.image output,
    let mass := ∑ i ∈ Finset.univ.filter (fun i => output i = z), weight i
    mass * Real.log mass

end ArithmeticKakeya


