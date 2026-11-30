-- Prove2me | solution 1 for LiCriterion.xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:15.040088+00:00
-- url     : https://prove2.me/submissions/4f493d70-d9e8-4a82-a154-e382e9e1ae86

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_f4.hex_d7.Thm_LiCriterion_xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {r : ℝ} (hr_lt_one : r < 1)
    {ρ : NontrivialZero} (hρ : (1 : ℝ) ≤ ‖ρ.val‖) :
    ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖xiPairedFactor ρ (1 / (1 - z)) - 1‖
        ≤ (4 * ((1 / (1 - r) + (1 / 2 : ℝ)) ^ 2)) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  intro z hz
  exact xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm
    (r := r) hr_lt_one (z := z) hz (ρ := ρ) hρ
end LiCriterion
