-- Prove2me | solution 1 for LiCriterion.xiPairedLinearFactor_phi_ne_zero_of_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:39.111163+00:00
-- url     : https://prove2.me/submissions/4fbe36ad-651c-470c-a006-a13530400d14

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
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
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
theorem _root_.solution {z : ℂ}
    (hz1 : z ≠ (1 : ℂ))
    (hzavoid : ∀ ρ : NontrivialZero, z ≠ 1 - 1 / (ρ.val : ℂ))
    (ρ : NontrivialZero) :
    xiPairedLinearFactor ρ (1 / (1 - z)) ≠ 0 := by
  have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  intro h
  have hmul :
      (1 - (1 / (1 - z) : ℂ) / ρ.val) *
        (1 - (1 / (1 - z) : ℂ) / (pairedZero ρ).val) = 0 := by
    simpa [xiPairedLinearFactor] using h
  rcases mul_eq_zero.mp hmul with hleft | hright
  · have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    have hdiv : (1 / (1 - z) : ℂ) / ρ.val = 1 := by
      simpa using (sub_eq_zero.mp hleft).symm
    have hEq : z = 1 - 1 / (ρ.val : ℂ) := by
      have h1 : (1 / (1 - z) : ℂ) = ρ.val := by
        exact (div_eq_one_iff_eq hρ0).mp hdiv
      have h2 : (ρ.val : ℂ) * ((1 : ℂ) - z) = 1 := by
        calc
          (ρ.val : ℂ) * ((1 : ℂ) - z) = (1 / (1 - z) : ℂ) * ((1 : ℂ) - z) := by simp [h1]
          _ = 1 := by field_simp [hzsub]
      have h3 : (1 : ℂ) - z = (1 : ℂ) / ρ.val := by
        apply (eq_div_iff hρ0).2
        simpa [mul_comm] using h2
      calc
        z = 1 - ((1 : ℂ) - z) := by ring
        _ = 1 - 1 / (ρ.val : ℂ) := by simp [h3]
    exact hzavoid ρ hEq
  · have hpair0 : ((pairedZero ρ).val : ℂ) ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
    have hdiv : (1 / (1 - z) : ℂ) / (pairedZero ρ).val = 1 := by
      simpa using (sub_eq_zero.mp hright).symm
    have hEq : z = 1 - 1 / ((pairedZero ρ).val : ℂ) := by
      have h1 : (1 / (1 - z) : ℂ) = (pairedZero ρ).val := by
        exact (div_eq_one_iff_eq hpair0).mp hdiv
      have h2 : ((pairedZero ρ).val : ℂ) * ((1 : ℂ) - z) = 1 := by
        calc
          ((pairedZero ρ).val : ℂ) * ((1 : ℂ) - z)
              = (1 / (1 - z) : ℂ) * ((1 : ℂ) - z) := by simp [h1]
          _ = 1 := by field_simp [hzsub]
      have h3 : (1 : ℂ) - z = (1 : ℂ) / (pairedZero ρ).val := by
        apply (eq_div_iff hpair0).2
        simpa [mul_comm] using h2
      calc
        z = 1 - ((1 : ℂ) - z) := by ring
        _ = 1 - 1 / ((pairedZero ρ).val : ℂ) := by simp [h3]
    exact hzavoid (pairedZero ρ) hEq
end LiCriterion
