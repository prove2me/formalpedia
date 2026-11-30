-- Prove2me | solution 1 for LiCriterion.xiPairedFactor_phi_multipliableLocallyUniformlyOn_ball_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:05.472065+00:00
-- url     : https://prove2.me/submissions/e0d23e9d-1b47-4175-8c6b-21dfb87ad743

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
import Theorems.hex_b8.hex_bd.Thm_LiCriterion_eventually_le_norm_of_summable_inv_norm_sq
import Theorems.hex_a3.hex_29.Thm_LiCriterion_xiPairedFactor_phi_differentiableOn_ball
import Theorems.hex_3b.hex_35.Thm_LiCriterion_xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm_on_ball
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
theorem _root_.solution
    {r : ℝ} (hr_lt_one : r < 1)
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2)) :
    MultipliableLocallyUniformlyOn
      (fun ρ : NontrivialZero => fun z : ℂ => xiPairedFactor ρ (1 / (1 - z)))
      (Metric.ball (0 : ℂ) r) := by
  classical
  let K : Set ℂ := Metric.ball (0 : ℂ) r
  let g : NontrivialZero → ℂ → ℂ :=
    fun ρ z => xiPairedFactor ρ (1 / (1 - z)) - 1
  let C : ℝ := (4 * ((1 / (1 - r) + (1 / 2 : ℝ)) ^ 2))
  let u : NontrivialZero → ℝ := fun ρ => C * ((1 : ℝ) / ‖ρ.val‖ ^ 2)
  have hu : Summable u := by
    simpa [u] using (hgenus.mul_left C)
  have hbound :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, ∀ z ∈ K, ‖g ρ z‖ ≤ u ρ := by
    have hlarge :
        ∀ᶠ ρ : NontrivialZero in Filter.cofinite, (1 : ℝ) ≤ ‖ρ.val‖ :=
      eventually_le_norm_of_summable_inv_norm_sq hgenus (R := 1) (by norm_num)
    filter_upwards [hlarge] with ρ hρ z hz
    have h :=
      xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm_on_ball (r := r) hr_lt_one (ρ := ρ) hρ z hz
    simpa [g, u, C] using h
  have hcts : ∀ ρ : NontrivialZero, ContinuousOn (g ρ) K := by
    intro ρ
    have hdiff :
        DifferentiableOn ℂ (fun z : ℂ => xiPairedFactor ρ (1 / (1 - z))) K :=
      xiPairedFactor_phi_differentiableOn_ball (r := r) hr_lt_one ρ
    simpa [g, Pi.sub_def] using (hdiff.continuousOn.sub continuousOn_const)
  have ht : MultipliableLocallyUniformlyOn (fun ρ z ↦ (1 : ℂ) + g ρ z) K :=
    Summable.multipliableLocallyUniformlyOn_one_add (K := K) Metric.isOpen_ball hu hbound hcts
  simpa [K, g, add_sub_assoc] using ht
end LiCriterion
