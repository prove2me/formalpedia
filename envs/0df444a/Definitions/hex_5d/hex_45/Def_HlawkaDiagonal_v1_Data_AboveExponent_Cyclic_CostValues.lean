-- Prove2me | Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:44:12.668+00:00
-- url     : https://prove2.me/theorems/5d45c605-a021-5d55-a6a2-7b21aed370ab
-- title:
--   Frozen data: CostValues
-- statement:
--   Exact original required definitions; previously public scalar gradients and cyclic functions are reused. No theorem or capstone is bundled.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Cyclic/CostValues.lean; Git blob a3952596ccd82a85abb35d8182a92df52ba35e09; source SHA-256 a3894b4d5d4037b7b239f917c3c07786c381812da67ef370785351976e66c4d6; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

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
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

noncomputable def cyclicCostPerInput (p ell t : ℝ) : ℝ :=
  (2 - ell) * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p t + ell * (3 : ℝ) ^ (1 / p) * (2 - t) / 3 - _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p t

noncomputable def cyclicCostSlope (p ell t : ℝ) : ℝ :=
  (2 - ell) * t ^ (p - 1) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p t ^ (p - 1) -
    ell * (3 : ℝ) ^ (1 / p) / 3 +
      2 * _root_.HlawkaSchatten.powerGradient p (1 - t) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p t ^ (p - 1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


