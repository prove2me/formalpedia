-- Prove2me | Definitions.hex_e1.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveData
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveData
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-17T21:56:17.087675+00:00
-- url     : https://prove2.me/theorems/e1830d35-05a2-5db8-9671-d872c24d7e7d
-- title:
--   Final local support: TrialCurveData
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Reduction/TrialCurveData.lean; Git blob d98ce20c1a2357425caf10f97eb6be8ab411ff12; source SHA-256 89b940276d0119470cbfed8749c9b6c670dd09f5187899ce1257e06597ba74de; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

def curveTrialTable : Fin 4 → Fin 4 → CurveTrialFences :=
  ![
    ![
      {
        zPowLeft := (4165359173 / 4294967296 : ℚ)
        xLeft := (102713263549 / 68719476736 : ℚ)
        root3Left := (103097394967 / 68719476736 : ℚ)
        zPowRight := (66609626723 / 68719476736 : ℚ)
        xRight := (25497887479 / 17179869184 : ℚ)
        root3Right := (25593228239 / 17179869184 : ℚ)
        innerLower := (10809 / 17179869184 : ℚ)
        zLower := (68719508109 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (62514792985 / 68719476736 : ℚ)
        xLeft := (50622080429 / 34359738368 : ℚ)
        root3Left := (25593228239 / 17179869184 : ℚ)
        zPowRight := (7801504247 / 8589934592 : ℚ)
        xRight := (12569693835 / 8589934592 : ℚ)
        root3Right := (101678023791 / 68719476736 : ℚ)
        innerLower := (734473 / 68719476736 : ℚ)
        zLower := (1073750009 / 1073741824 : ℚ)
      },
      {
        zPowLeft := (29210876365 / 34359738368 : ℚ)
        xLeft := (99836909029 / 68719476736 : ℚ)
        root3Left := (101678023791 / 68719476736 : ℚ)
        zPowRight := (58259910323 / 68719476736 : ℚ)
        xRight := (49591815731 / 34359738368 : ℚ)
        root3Right := (12626370721 / 8589934592 : ℚ)
        innerLower := (2592761 / 68719476736 : ℚ)
        zLower := (68721294843 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (54385297409 / 68719476736 : ℚ)
        xLeft := (49245317253 / 34359738368 : ℚ)
        root3Left := (12626370721 / 8589934592 : ℚ)
        zPowRight := (54171965901 / 68719476736 : ℚ)
        xRight := (97869079315 / 68719476736 : ℚ)
        root3Right := (100370113325 / 68719476736 : ℚ)
        innerLower := (181163 / 2147483648 : ℚ)
        zLower := (68723474595 / 68719476736 : ℚ)
      }
    ],
    ![
      {
        zPowLeft := (25313554095 / 34359738368 : ℚ)
        xLeft := (48620454677 / 34359738368 : ℚ)
        root3Left := (100370113325 / 68719476736 : ℚ)
        zPowRight := (25114313651 / 34359738368 : ℚ)
        xRight := (96324878451 / 68719476736 : ℚ)
        root3Right := (49708051611 / 34359738368 : ℚ)
        innerLower := (4628983 / 34359738368 : ℚ)
        zLower := (34362850011 / 34359738368 : ℚ)
      },
      {
        zPowLeft := (46980300849 / 68719476736 : ℚ)
        xLeft := (95761196585 / 68719476736 : ℚ)
        root3Left := (49708051611 / 34359738368 : ℚ)
        zPowRight := (5816503677 / 8589934592 : ℚ)
        xRight := (94907240709 / 68719476736 : ℚ)
        root3Right := (98517422785 / 68719476736 : ℚ)
        innerLower := (3223897 / 17179869184 : ℚ)
        zLower := (4295495737 / 4294967296 : ℚ)
      },
      {
        zPowLeft := (43381056061 / 68719476736 : ℚ)
        xLeft := (23592795753 / 17179869184 : ℚ)
        root3Left := (98517422785 / 68719476736 : ℚ)
        zPowRight := (42893106819 / 68719476736 : ℚ)
        xRight := (2924203939 / 2147483648 : ℚ)
        root3Right := (48834714127 / 34359738368 : ℚ)
        innerLower := (8452423 / 34359738368 : ℚ)
        zLower := (17182573507 / 17179869184 : ℚ)
      },
      {
        zPowLeft := (4981528575 / 8589934592 : ℚ)
        xLeft := (93066670531 / 68719476736 : ℚ)
        root3Left := (48834714127 / 34359738368 : ℚ)
        zPowRight := (19667246617 / 34359738368 : ℚ)
        xRight := (23080766275 / 17179869184 : ℚ)
        root3Right := (96867978343 / 68719476736 : ℚ)
        innerLower := (10615435 / 34359738368 : ℚ)
        zLower := (17183185803 / 17179869184 : ℚ)
      }
    ],
    ![
      {
        zPowLeft := (36771787787 / 68719476736 : ℚ)
        xLeft := (91902707877 / 68719476736 : ℚ)
        root3Left := (96867978343 / 68719476736 : ℚ)
        zPowRight := (1126881781 / 2147483648 : ℚ)
        xRight := (90983775101 / 68719476736 : ℚ)
        root3Right := (95865433905 / 68719476736 : ℚ)
        innerLower := (23229263 / 68719476736 : ℚ)
        zLower := (68733551761 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (16967591527 / 34359738368 : ℚ)
        xLeft := (90644633459 / 68719476736 : ℚ)
        root3Left := (95865433905 / 68719476736 : ℚ)
        zPowRight := (33217309217 / 68719476736 : ℚ)
        xRight := (89798437741 / 68719476736 : ℚ)
        root3Right := (94931342955 / 68719476736 : ℚ)
        innerLower := (24023835 / 68719476736 : ℚ)
        zLower := (68733604917 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (7791433595 / 17179869184 : ℚ)
        xLeft := (89479573049 / 68719476736 : ℚ)
        root3Left := (94931342955 / 68719476736 : ℚ)
        zPowRight := (7612324631 / 17179869184 : ℚ)
        xRight := (88699255857 / 68719476736 : ℚ)
        root3Right := (47029483239 / 34359738368 : ℚ)
        innerLower := (3089927 / 8589934592 : ℚ)
        zLower := (8591699811 / 8589934592 : ℚ)
      },
      {
        zPowLeft := (7119856565 / 17179869184 : ℚ)
        xLeft := (44200325103 / 34359738368 : ℚ)
        root3Left := (47029483239 / 34359738368 : ℚ)
        zPowRight := (27771623931 / 68719476736 : ℚ)
        xRight := (10960024501 / 8589934592 : ℚ)
        root3Right := (93242417673 / 68719476736 : ℚ)
        innerLower := (25337275 / 68719476736 : ℚ)
        zLower := (68733549253 / 68719476736 : ℚ)
      }
    ],
    ![
      {
        zPowLeft := (26043793765 / 68719476736 : ℚ)
        xLeft := (43712254349 / 34359738368 : ℚ)
        root3Left := (93242417673 / 68719476736 : ℚ)
        zPowRight := (24927792527 / 68719476736 : ℚ)
        xRight := (43181423605 / 34359738368 : ℚ)
        root3Right := (92021536337 / 68719476736 : ℚ)
        innerLower := (347205 / 1073741824 : ℚ)
        zLower := (68731285823 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (23427123595 / 68719476736 : ℚ)
        xLeft := (86149975863 / 68719476736 : ℚ)
        root3Left := (92021536337 / 68719476736 : ℚ)
        zPowRight := (22363199987 / 68719476736 : ℚ)
        xRight := (85203286967 / 68719476736 : ℚ)
        root3Right := (90915807255 / 68719476736 : ℚ)
        innerLower := (9613405 / 34359738368 : ℚ)
        zLower := (34364635897 / 34359738368 : ℚ)
      },
      {
        zPowLeft := (10468935203 / 34359738368 : ℚ)
        xLeft := (85009020505 / 68719476736 : ℚ)
        root3Left := (90915807255 / 68719476736 : ℚ)
        zPowRight := (9966286199 / 34359738368 : ℚ)
        xRight := (84161920833 / 68719476736 : ℚ)
        root3Right := (44954871511 / 34359738368 : ℚ)
        innerLower := (16743157 / 68719476736 : ℚ)
        zLower := (68727667599 / 68719476736 : ℚ)
      },
      {
        zPowLeft := (18589575099 / 68719476736 : ℚ)
        xLeft := (20996409363 / 17179869184 : ℚ)
        root3Left := (44954871511 / 34359738368 : ℚ)
        zPowRight := (17648018967 / 68719476736 : ℚ)
        xRight := (10403159631 / 8589934592 : ℚ)
        root3Right := (88990504437 / 68719476736 : ℚ)
        innerLower := (14670921 / 68719476736 : ℚ)
        zLower := (68726379571 / 68719476736 : ℚ)
      }
    ]
  ]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


