-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_rpow
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:45:24.315575+00:00
-- url     : https://prove2.me/submissions/0bf0d005-6157-4c81-b40f-0dc13b4ada38

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Theorems.hex_c4.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_base_pos

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
theorem solution {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ^ p = 1 - T ^ p := by
  rw [largePairB, ← Real.rpow_mul (largePair_base_pos hp hT hT1).le,
    one_div_mul_cancel hp.ne', Real.rpow_one]
