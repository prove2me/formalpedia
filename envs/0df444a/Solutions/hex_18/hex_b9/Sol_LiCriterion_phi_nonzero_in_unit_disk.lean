-- Prove2me | solution 1 for LiCriterion.phi_nonzero_in_unit_disk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:16.184466+00:00
-- url     : https://prove2.me/submissions/5b864d62-08ba-44b1-bec9-ea4b483dd63d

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
import Theorems.hex_53.hex_db.Thm_LiCriterion_modulus_criterion


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {f : ℂ → ℂ} (_hf_entire : Differentiable ℂ f)
    (h_zeros : ∀ ρ, f ρ = 0 → ρ ≠ 0 → ρ.re ≤ 1 / 2)
    {z : ℂ} (hz : ‖z‖ < 1) : phi f z ≠ 0 := by
  intro h_contra
  unfold phi at h_contra
  -- If phi f z = 0, then f(1/(1-z)) = 0
  -- So 1/(1-z) is a zero of f, call it ρ
  have h_nonzero : 1 - z ≠ 0 := by
    intro h_eq
    have z_eq_one : z = 1 := by
      rw [sub_eq_zero] at h_eq
      exact h_eq.symm
    have norm_one : ‖(1 : ℂ)‖ = 1 := by norm_num
    rw [z_eq_one] at hz
    rw [norm_one] at hz
    exact absurd hz (lt_irrefl 1)
  set ρ := 1 / (1 - z) with hρ_def
  have hρ_zero : f ρ = 0 := h_contra
  have hρ_ne : ρ ≠ 0 := by
    rw [hρ_def]
    exact one_div_ne_zero h_nonzero
  -- By hypothesis, Re(ρ) ≤ 1 / 2
  have h_re : ρ.re ≤ 1 / 2 := h_zeros ρ hρ_zero hρ_ne
  -- But by modulus_criterion, |z| < 1 implies |1 - 1 / ρ| < 1, which means Re(ρ) > 1 / 2
  have h_eq : z = 1 - 1 / ρ := by
    rw [hρ_def]
    field_simp
    ring
  rw [h_eq] at hz
  have h_mod : ρ.re > 1 / 2 := by
    rw [← modulus_criterion ρ hρ_ne]
    exact hz
  -- Contradiction
  linarith
end LiCriterion
