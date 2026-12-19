-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14.coverage_part5
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:58:06.57801+00:00
-- url     : https://prove2.me/submissions/d9d0c3d7-9074-4b9d-a305-9a99c352fcab

import Definitions.hex_d2.hex_e5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell14Final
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
import Theorems.hex_07.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra3
import Theorems.hex_10.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell14_tetra4
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
set_option maxHeartbeats 0
private theorem port_branch_1 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs144 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ))
    (hs145 : ¬ (0 ≤ (-25228100 / 16519027 : ℝ) * a + (1250 / 443 : ℝ) * b + (-25 / 7 : ℝ) * m + (50443265 / 16519027 : ℝ)))
    (hs147 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))
    (hs148 : ¬ (0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)))
    (hs150 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (125 / 17 : ℝ) * m + (-90 / 17 : ℝ) := by linarith
  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ) := by linarith
  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (-133175 / 14076 : ℝ) * m + (23801 / 2346 : ℝ) := by linarith
  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (8048800 / 1558917 : ℝ) * m + (-3300212 / 519639 : ℝ) := by linarith
  exact tetra3 a b m hq0 hq1 hq2 hq3
private theorem port_branch_2 (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs144 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ))
    (hs145 : ¬ (0 ≤ (-25228100 / 16519027 : ℝ) * a + (1250 / 443 : ℝ) * b + (-25 / 7 : ℝ) * m + (50443265 / 16519027 : ℝ)))
    (hs147 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))
    (hs148 : ¬ (0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)))
    (hs150 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs152 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ))
    (hs153 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  have hq0 : 0 ≤ (-125 / 18 : ℝ) * m + (125 / 18 : ℝ) := by linarith
  have hq1 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ) := by linarith
  have hq2 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ) := by linarith
  have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (-1725 / 124 : ℝ) * b + (96107 / 8928 : ℝ) * m + (-96107 / 8928 : ℝ) := by linarith
  exact tetra4 a b m hq0 hq1 hq2 hq3
theorem _root_.solution :
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs144 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ))
    (hs145 : ¬ (0 ≤ (-25228100 / 16519027 : ℝ) * a + (1250 / 443 : ℝ) * b + (-25 / 7 : ℝ) * m + (50443265 / 16519027 : ℝ)))
    (hs147 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))
    (hs148 : ¬ (0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)))
    (hs150 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) ∧
(∀ (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (hs1 : ¬ (0 ≤ (159070 / 165137 : ℝ) * a + (125 / 31 : ℝ) * b + (-95 / 62 : ℝ) * m + (176383 / 330274 : ℝ)))
    (hs143 : 0 ≤ (117300 / 37289 : ℝ) * a + (25 / 7 : ℝ) * m + (-142806 / 37289 : ℝ))
    (hs144 : 0 ≤ (11464100 / 2359861 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-1922140 / 2359861 : ℝ))
    (hs145 : ¬ (0 ≤ (-25228100 / 16519027 : ℝ) * a + (1250 / 443 : ℝ) * b + (-25 / 7 : ℝ) * m + (50443265 / 16519027 : ℝ)))
    (hs147 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (-1247 / 884 : ℝ) * m + (5273 / 11050 : ℝ))
    (hs148 : ¬ (0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-321952 / 106743 : ℝ) * m + (3300212 / 889525 : ℝ)))
    (hs150 : ¬ (0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (-92025 / 30124 : ℝ) * m + (37651 / 15062 : ℝ)))
    (hs152 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (2747 / 1152 : ℝ) * m + (-3035 / 1152 : ℝ))
    (hs153 : 0 ≤ (-7675 / 496 : ℝ) * a + (6125 / 496 : ℝ) * b + (-221585 / 35712 : ℝ) * m + (266225 / 35712 : ℝ)),
∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m) := by
  exact ⟨port_branch_1, port_branch_2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell14
