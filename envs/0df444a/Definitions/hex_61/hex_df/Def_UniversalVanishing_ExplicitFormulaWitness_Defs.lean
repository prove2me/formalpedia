-- Prove2me | Definitions.hex_61.hex_df.Def_UniversalVanishing_ExplicitFormulaWitness_Defs
-- name    : UniversalVanishing_ExplicitFormulaWitness_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:03:01.804337+00:00
-- url     : https://prove2.me/theorems/61dff65e-243e-5fd4-86f5-2670fa5d3e32
-- title:
--   UniversalVanishing ExplicitFormulaWitness
-- statement:
--   Definitions for UniversalVanishing.ExplicitWitness: E4Witness
-- source:
--   Attached universal-vanishing-3.zip, normalized from UniversalVanishing.ExplicitWitness; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
import Definitions.hex_4e.hex_34.Def_UniversalVanishing_ExplicitWindowFinset_Defs

open Complex Filter Set
open scoped Topology Nat.Prime Chebyshev Classical

namespace UniversalVanishing.ExplicitFormula

/-- A witness of the endpoint-normalized explicit formula with height-ordered zero-window convergence. -/
def E4Witness : Prop :=
  (∃ S : ℝ → ℂ,
  (∀ x : ℝ, 1 < x →
    Tendsto (fun N : ℕ => zeroWindowSum x (N : ℝ)) atTop (𝓝 (S x))) ∧
  (∀ x : ℝ, 1 < x →
    (normalizedPsi x : ℂ) = (x : ℂ) + S x -
      (Real.log (2 * Real.pi) : ℂ) - (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ))

)

end UniversalVanishing.ExplicitFormula


