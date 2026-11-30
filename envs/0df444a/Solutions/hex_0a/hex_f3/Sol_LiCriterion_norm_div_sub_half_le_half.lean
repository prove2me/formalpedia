-- Prove2me | solution 1 for LiCriterion.norm_div_sub_half_le_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:57.848445+00:00
-- url     : https://prove2.me/submissions/591b89db-de1c-4bf7-8a64-f50e3d297b70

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
theorem _root_.solution (s ρ : ℂ) (hρ1 : (1 : ℝ) ≤ ‖ρ‖)
    (hρbig : (4 * ‖s - (1 / 2 : ℂ)‖ : ℝ) ≤ ‖ρ‖) :
    ‖(s - (1 / 2 : ℂ)) / (ρ - (1 / 2 : ℂ))‖ ≤ (1 / 2 : ℝ) := by
  have hden_ge0 : (‖ρ‖ : ℝ) - (1 / 2 : ℝ) ≤ ‖ρ - (1 / 2 : ℂ)‖ := by
    simpa using (norm_sub_norm_le ρ (1 / 2 : ℂ))
  have hden_ge : (‖ρ‖ : ℝ) / 2 ≤ ‖ρ - (1 / 2 : ℂ)‖ := by
    have : (‖ρ‖ : ℝ) / 2 ≤ (‖ρ‖ : ℝ) - (1 / 2 : ℝ) := by linarith [hρ1]
    exact le_trans this hden_ge0
  have hρpos : 0 < ‖ρ‖ := lt_of_lt_of_le (by norm_num) hρ1
  have hhalfpos : 0 < (‖ρ‖ / 2 : ℝ) := by nlinarith
  have hw : ‖(s - (1 / 2 : ℂ)) / (ρ - (1 / 2 : ℂ))‖ = ‖s - (1 / 2 : ℂ)‖ / ‖ρ - (1 / 2 : ℂ)‖ := by
    simp
  have h1 : ‖s - (1 / 2 : ℂ)‖ / ‖ρ - (1 / 2 : ℂ)‖ ≤ ‖s - (1 / 2 : ℂ)‖ / (‖ρ‖ / 2) := by
    exact
      div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ‖s - (1 / 2 : ℂ)‖) hhalfpos hden_ge
  have h2' : (2 * ‖s - (1 / 2 : ℂ)‖ : ℝ) / ‖ρ‖ ≤ (1 / 2 : ℝ) := by
    have : (2 * ‖s - (1 / 2 : ℂ)‖ : ℝ) ≤ (1 / 2 : ℝ) * ‖ρ‖ := by
      nlinarith [hρbig]
    exact (div_le_iff₀ hρpos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
  have hrewrite : ‖s - (1 / 2 : ℂ)‖ / (‖ρ‖ / 2) = (2 * ‖s - (1 / 2 : ℂ)‖) / ‖ρ‖ := by
    field_simp [hρpos.ne']
  have h2 : ‖s - (1 / 2 : ℂ)‖ / (‖ρ‖ / 2) ≤ (1 / 2 : ℝ) := by
    rw [hrewrite]
    exact h2'
  have : ‖s - (1 / 2 : ℂ)‖ / ‖ρ - (1 / 2 : ℂ)‖ ≤ (1 / 2 : ℝ) := le_trans h1 h2
  simpa [hw] using this
end LiCriterion
