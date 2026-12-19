-- Prove2me | Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:44:27.674639+00:00
-- url     : https://prove2.me/theorems/8074d663-c235-585f-9e67-d1decc8ea64a
-- title:
--   Frozen data: LargePairChart
-- statement:
--   Exact original required definitions; previously public scalar gradients and cyclic functions are reused. No theorem or capstone is bundled.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairChart.lean; Git blob bc0c96a069837f552d4794e8ab0f2129825ab24c; source SHA-256 2d9e0dda43675cda489c103ee241646f535e933efc28387856966582a2632dc5; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

noncomputable def largePairV (p r T : ℝ) : ℝ := largePairB p T * r / T

noncomputable def largePairD (p r κ T : ℝ) : ℝ := 1 - κ * largePairV p r T

noncomputable def largePairL (p r κ T : ℝ) : ℝ :=
  κ * r / (T * largePairB p T ^ (p - 1) * largePairD p r κ T)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


