-- Prove2me | Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:44:46.547254+00:00
-- url     : https://prove2.me/theorems/558305a2-dd4b-55fd-ae43-6f2871cbd4ff
-- title:
--   Frozen data: LargePairKernelFunction
-- statement:
--   Exact original required definitions; previously public scalar gradients and cyclic functions are reused. No theorem or capstone is bundled.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairKernelFunction.lean; Git blob db26b23731d42f1ac0ee651b641c820d7c0fc753; source SHA-256 063c29a2693fc51081eeb4523ff662f61d13c972a661923aa2335e761ebef484; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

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
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

noncomputable def largePairK1 (p r C κ T : ℝ) : ℝ :=
  T ^ (p - 2) * largePairH p r C T ^ 2 /
    (largePairR p r C κ T * largePairD p r κ T ^ 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


