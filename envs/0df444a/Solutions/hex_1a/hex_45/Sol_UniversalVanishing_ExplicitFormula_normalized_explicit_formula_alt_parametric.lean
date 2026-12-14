-- Prove2me | solution 1 for UniversalVanishing.ExplicitFormula.normalized_explicit_formula_alt_parametric
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:45:21.196345+00:00
-- url     : https://prove2.me/submissions/11ebf9ca-4fdf-4937-9ee8-ab107497f0d7

import Theorems.hex_46.hex_81.Thm_UniversalVanishing_ExplicitFormula_normalized_explicit_formula_parametric
import Definitions.hex_61.hex_df.Def_UniversalVanishing_ExplicitFormulaWitness_Defs

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev
open UniversalVanishing.ExplicitFormula


theorem solution
    {x : ℝ} (hx : 1 < x) (hE4 : UniversalVanishing.ExplicitFormula.E4Witness) :
    normalizedPsi x + (Real.log (2 * Real.pi) : ℂ) +
      (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ) =
      (x : ℂ) + (Classical.choose hE4) x := by
  rw [UniversalVanishing.ExplicitFormula.normalized_explicit_formula_parametric hx hE4]
  ring
