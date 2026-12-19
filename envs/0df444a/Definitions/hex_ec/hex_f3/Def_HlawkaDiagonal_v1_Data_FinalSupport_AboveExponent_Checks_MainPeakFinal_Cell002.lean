-- Prove2me | Definitions.hex_ec.hex_f3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell002
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell002
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T04:50:25.049845+00:00
-- url     : https://prove2.me/theorems/ecf39650-4de0-5330-9eb4-481d82e29883
-- title:
--   Final local support: Cell002
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakFinal/Cell002.lean; Git blob 66ea09a0edf72622a20181889f8c691873b4dcc4; source SHA-256 a9d5da4a7e2a29c2f631e3a1e781d3df6be857c02e711cbaf47ad868892a89b1; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def xyz : Fin 3 → ℚ := ![(10129 / 25000), (110601 / 250000), (471021 / 1000000)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params0 : PeakParameters :=
  ⟨2,0,![(7 / 10), (19 / 50), (19 / 50)],xyz,![(43833 / 100000), (416007 / 1000000), (1741 / 5000)],![(0 / 1), (639 / 8000), (177153 / 1000000), (85373 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params1 : PeakParameters :=
  ⟨2,1,![(7 / 10), (19 / 50), (3 / 5)],xyz,![(565199 / 1000000), (16459 / 31250), (88437 / 200000)],![(18237 / 1000000), (15073 / 125000), (222673 / 1000000), (28849 / 200000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params2 : PeakParameters :=
  ⟨2,2,![(7 / 10), (7 / 10), (19 / 50)],xyz,![(138603 / 250000), (546233 / 1000000), (58251 / 125000)],![(10877 / 500000), (16081 / 125000), (6279 / 50000), (218843 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params3 : PeakParameters :=
  ⟨2,3,![(7 / 10), (7 / 10), (3 / 5)],xyz,![(64821 / 100000), (624237 / 1000000), (533981 / 1000000)],![(19857 / 500000), (80123 / 500000), (80123 / 500000), (5721 / 31250)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params4 : PeakParameters :=
  ⟨2,4,![(1 / 1), (19 / 50), (19 / 50)],xyz,![(113959 / 250000), (54733 / 125000), (357389 / 1000000)],![(0 / 1), (0 / 1), (35709 / 200000), (83801 / 500000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params5 : PeakParameters :=
  ⟨2,5,![(1 / 1), (19 / 50), (3 / 5)],xyz,![(509959 / 1000000), (114563 / 250000), (396181 / 1000000)],![(6211 / 1000000), (0 / 1), (50371 / 250000), (114887 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params6 : PeakParameters :=
  ⟨2,6,![(1 / 1), (7 / 10), (19 / 50)],xyz,![(128371 / 250000), (495789 / 1000000), (220097 / 500000)],![(196 / 15625), (15711 / 1000000), (106363 / 1000000), (195999 / 1000000)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainPeak
def params7 : PeakParameters :=
  ⟨2,7,![(1 / 1), (7 / 10), (3 / 5)],xyz,![(568307 / 1000000), (136539 / 250000), (99191 / 200000)],![(729 / 25000), (37113 / 1000000), (65677 / 500000), (9469 / 62500)]⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002


