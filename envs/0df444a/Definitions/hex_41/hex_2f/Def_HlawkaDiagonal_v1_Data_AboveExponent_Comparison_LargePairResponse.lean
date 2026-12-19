-- Prove2me | Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:44:27.090941+00:00
-- url     : https://prove2.me/theorems/412f2867-f0ac-5748-9bc8-904d3516d8e8
-- title:
--   Frozen data: LargePairResponse
-- statement:
--   Exact original required definitions; previously public scalar gradients and cyclic functions are reused. No theorem or capstone is bundled.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairResponse.lean; Git blob 87627e1fee9da4d78e0cbdf48bb766ea45224bfd; source SHA-256 0a2101d585622a69b0dd8ecf4dc079cd114d82acf90b6051d28c36689d17afc4; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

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

noncomputable def largePairH (p r C T : ℝ) : ℝ :=
  (1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T)) / T ^ p

noncomputable def largePairR (p r C κ T : ℝ) : ℝ :=
  (1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1)) / T ^ p
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


