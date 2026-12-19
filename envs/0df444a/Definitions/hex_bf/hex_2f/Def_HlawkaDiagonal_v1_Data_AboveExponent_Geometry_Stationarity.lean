-- Prove2me | Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:44:12.02818+00:00
-- url     : https://prove2.me/theorems/bf2f2dc3-d9cb-5634-953f-3f1f2f56e5e1
-- title:
--   Frozen data: Stationarity
-- statement:
--   Exact original required definitions; previously public scalar gradients and cyclic functions are reused. No theorem or capstone is bundled.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/Stationarity.lean; Git blob e5490a1c6897e33c87e220d47403c794c881d7b3; source SHA-256 4e35b503a921dcb65dfc39d3ce7f0848c5e985e19020c865cbddf8b0584a0d91; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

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


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
variable {ι : Type*} [Fintype ι]
/-- The actual sum of the three input vectors. -/
noncomputable def stationarityTotal (X : Fin 3 → ι → ℝ) : ι → ℝ := ∑ j, X j

/-- The actual pair opposite an input. -/
noncomputable def stationarityPair (X : Fin 3 → ι → ℝ) (j : Fin 3) : ι → ℝ :=
  stationarityTotal X - X j
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


