-- Prove2me | Definitions.hex_8c.hex_2c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainRow1
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainRow1
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T22:26:54.827297+00:00
-- url     : https://prove2.me/theorems/8c2c75e3-7414-533d-8e8e-e8e5b06d72b9
-- title:
--   Final local support: MainRow1
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFinal/MainRow1.lean; Git blob 86995170e58f35f9621015fb677ff8b21481fd94; source SHA-256 6701a3fdb486221ecbb79a3ce04cf11303024ef37f1dcfd0d45463319569e8f8; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1
open HlawkaSchatten.AboveExponent.Checks.Support
def row : Row :=
  ⟨(0 / 1), (2012091 / 1000000), [
    ⟨[⟨(158437 / 425000), [⟨17, 10, (228371 / 1000000), (3177770909 / 17000000000), (0 / 1), (0 / 1), (2 / 1), (5865653 / 100000000), .capped⟩,
⟨17, 10, (6166017 / 100000000), (3159709091 / 17000000000), (0 / 1), (0 / 1), (1 / 1), (245969 / 100000000), .capped⟩,
⟨17, 10, (20833983 / 100000000), (3159709091 / 17000000000), (12091 / 1000000), (0 / 1), (1 / 1), (500577 / 10000000), .capped⟩,
⟨17, 10, (17747467 / 50000000), (3159709091 / 17000000000), (0 / 1), (0 / 1), (1 / 1), (1690841 / 10000000), .capped⟩]⟩]⟩,
    ⟨[⟨(89127 / 212500), [⟨17, 10, (58861 / 200000), (1787620239 / 8500000000), (0 / 1), (0 / 1), (2 / 1), (9177441 / 100000000), .capped⟩,
⟨17, 10, (3810753 / 20000000), (1777459761 / 8500000000), (0 / 1), (0 / 1), (1 / 1), (1609433 / 50000000), .capped⟩,
⟨17, 10, (1589247 / 20000000), (1777459761 / 8500000000), (12091 / 1000000), (0 / 1), (1 / 1), (388663 / 100000000), .capped⟩,
⟨17, 10, (3246197 / 10000000), (1777459761 / 8500000000), (0 / 1), (0 / 1), (1 / 1), (11739777 / 100000000), .capped⟩]⟩]⟩,
    ⟨[⟨(171187 / 850000), [⟨17, 10, (419189 / 1000000), (3433497659 / 34000000000), (0 / 1), (0 / 1), (1 / 1), (15910189 / 50000000), .capped⟩,
⟨17, 10, (15681897 / 100000000), (3413982341 / 34000000000), (0 / 1), (0 / 1), (1 / 1), (5720443 / 100000000), .capped⟩,
⟨17, 10, (15681897 / 100000000), (3413982341 / 34000000000), (12091 / 1000000), (0 / 1), (1 / 1), (6849873 / 100000000), .capped⟩]⟩,
⟨(345080219 / 9000000000), [⟨17, 10, (419189 / 1000000), (728049043 / 17000000000), (0 / 1), (1 / 9), (1 / 1), (37636259 / 100000000), .capped⟩,
⟨17, 10, (15681897 / 100000000), (723910957 / 17000000000), (0 / 1), (1 / 9), (1 / 1), (5711799 / 50000000), .capped⟩,
⟨17, 10, (15681897 / 100000000), (723910957 / 17000000000), (12091 / 1000000), (1 / 9), (1 / 1), (6316349 / 50000000), .capped⟩]⟩]⟩]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1


