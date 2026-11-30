-- Prove2me | solution 1 for LiCriterion.multipliable_xiPairedLinearFactor_withMultiplicity_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:21.026851+00:00
-- url     : https://prove2.me/submissions/77eac9eb-4758-4acd-95f3-c23c16c31725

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
import Theorems.hex_80.hex_43.Thm_LiCriterion_eventually_le_norm_of_summable_inv_norm_sq_withMultiplicity
import Theorems.hex_25.hex_92.Thm_LiCriterion_xiPairedLinearFactor_sub_one
import Theorems.hex_58.hex_ef.Thm_LiCriterion_inv_norm_mul_pairedZero_le_of_two_le_norm
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (s : ℂ)
    (hgenus : Summable (fun i : XiZeroWithMultiplicity => (1 : ℝ) / ‖i.1.val‖ ^ 2)) :
    Multipliable (fun i : XiZeroWithMultiplicity => xiPairedLinearFactor i.1 s) := by
  have hlarge :
      ∀ᶠ i : XiZeroWithMultiplicity in Filter.cofinite, (2 : ℝ) ≤ ‖i.1.val‖ := by
    exact eventually_le_norm_of_summable_inv_norm_sq_withMultiplicity hgenus (R := 2) (by norm_num)
  have hdom :
      Summable (fun i : XiZeroWithMultiplicity =>
        (‖s * (s - 1)‖ : ℝ) * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hgenus.mul_left ((‖s * (s - 1)‖ : ℝ) * (2 : ℝ)))
  have hnorm :
      Summable (fun i : XiZeroWithMultiplicity => ‖xiPairedLinearFactor i.1 s - 1‖) := by
    refine Summable.of_norm_bounded_eventually hdom ?_
    filter_upwards [hlarge] with i hi
    have hbound := inv_norm_mul_pairedZero_le_of_two_le_norm i.1 hi
    calc
      ‖‖xiPairedLinearFactor i.1 s - 1‖‖ = ‖xiPairedLinearFactor i.1 s - 1‖ := by simp
      _ = ‖s * (s - 1) / (i.1.val * (pairedZero i.1).val)‖ := by
            rw [xiPairedLinearFactor_sub_one]
      _ = ‖s * (s - 1)‖ * ((1 : ℝ) / ‖(i.1.val : ℂ) * (pairedZero i.1).val‖) := by
            rw [norm_div]
            ring
      _ ≤ ‖s * (s - 1)‖ * ((2 : ℝ) * ((1 : ℝ) / ‖i.1.val‖ ^ 2)) := by
            gcongr
  have hmul := _root_.multipliable_one_add_of_summable hnorm
  simpa [sub_eq_add_neg] using hmul
end LiCriterion
