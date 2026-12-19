-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyNorm_matched_defect
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:19:33.642021+00:00
-- url     : https://prove2.me/submissions/1d1f8abe-b956-43c9-a471-ab79b43db34d

import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_23.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_abs_le
import Theorems.hex_85.hex_27.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_lipschitz
import Theorems.hex_70.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_neg
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem entropy_match_core {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (a b c w : Fin 3 → ℝ) (hw : w = a + b + c) :
    |centeredEntropyNorm p a + centeredEntropyNorm p b + centeredEntropyNorm p c +
        centeredEntropyNorm p w - (centeredEntropyNorm p (w - a) +
          centeredEntropyNorm p (w - b) + centeredEntropyNorm p (w - c))| ≤
      ((107 / 50 : ℝ) + 39 * p / 20) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p a := by
  have hp0 : 0 < p := by linarith only [hp.1]
  let L : ℝ := (13 / 20 : ℝ) * p + 53 / 100
  have hba : b - (w - c) = -a := by
    rw [hw]
    ext i
    change b i - ((a i + b i + c i) - c i) = -a i
    ring
  have hca : c - (w - b) = -a := by
    rw [hw]
    ext i
    change c i - ((a i + b i + c i) - b i) = -a i
    ring
  have hwa : w - (w - a) = a := by
    ext i
    change w i - (w i - a i) = a i
    ring
  have ha := centeredEntropyNorm_abs_le hp0 a
  have hb := centeredEntropyNorm_lipschitz hp b (w - c)
  have hc := centeredEntropyNorm_lipschitz hp c (w - b)
  have hww := centeredEntropyNorm_lipschitz hp w (w - a)
  rw [hba, lpNorm_neg] at hb
  rw [hca, lpNorm_neg] at hc
  rw [hwa] at hww
  have htri : |centeredEntropyNorm p a +
      (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
      (centeredEntropyNorm p c - centeredEntropyNorm p (w - b)) +
      (centeredEntropyNorm p w - centeredEntropyNorm p (w - a))| ≤
      |centeredEntropyNorm p a| + |centeredEntropyNorm p b - centeredEntropyNorm p (w - c)| +
      |centeredEntropyNorm p c - centeredEntropyNorm p (w - b)| +
      |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| := by
    calc
      _ ≤ |centeredEntropyNorm p a + (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
          (centeredEntropyNorm p c - centeredEntropyNorm p (w - b))| +
          |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| := abs_add_le _ _
      _ ≤ (|centeredEntropyNorm p a + (centeredEntropyNorm p b - centeredEntropyNorm p (w - c))| +
          |centeredEntropyNorm p c - centeredEntropyNorm p (w - b)|) +
          |centeredEntropyNorm p w - centeredEntropyNorm p (w - a)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
  have he : centeredEntropyNorm p a + centeredEntropyNorm p b + centeredEntropyNorm p c +
      centeredEntropyNorm p w - (centeredEntropyNorm p (w - a) + centeredEntropyNorm p (w - b) +
        centeredEntropyNorm p (w - c)) = centeredEntropyNorm p a +
        (centeredEntropyNorm p b - centeredEntropyNorm p (w - c)) +
        (centeredEntropyNorm p c - centeredEntropyNorm p (w - b)) +
        (centeredEntropyNorm p w - centeredEntropyNorm p (w - a)) := by ring
  rw [he]
  nlinarith only [htri, ha, hb, hc, hww]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The same selected input pays every matched defect, including all zero inputs. -/
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (x : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    |(∑ j, centeredEntropyNorm p (x j)) + centeredEntropyNorm p (stationarityTotal x) -
      ∑ j, centeredEntropyNorm p (stationarityPair x j)| ≤
      ((107 / 50 : ℝ) + 39 * p / 20) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x i) := by
  have hsum (a b c : Fin 3) (hs : a = 0 ∧ b = 1 ∧ c = 2 ∨
      a = 1 ∧ b = 0 ∧ c = 2 ∨ a = 2 ∧ b = 0 ∧ c = 1) :
      stationarityTotal x = x a + x b + x c := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals ext k
    all_goals simp only [stationarityTotal, Fin.sum_univ_three, Pi.add_apply]
    all_goals ring
  fin_cases i
  · have hc := entropy_match_core hp (x 0) (x 1) (x 2) (stationarityTotal x)
      (hsum 0 1 2 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
  · have hc := entropy_match_core hp (x 1) (x 0) (x 2) (stationarityTotal x)
      (hsum 1 0 2 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
    all_goals congr 1 <;> ring
  · have hc := entropy_match_core hp (x 2) (x 0) (x 1) (stationarityTotal x)
      (hsum 2 0 1 (by simp))
    convert! hc using 1 <;> simp only [Fin.sum_univ_three, stationarityPair]
    all_goals congr 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
