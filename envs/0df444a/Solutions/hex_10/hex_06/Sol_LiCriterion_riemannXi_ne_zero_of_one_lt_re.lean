-- Prove2me | solution 1 for LiCriterion.riemannXi_ne_zero_of_one_lt_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:44.354848+00:00
-- url     : https://prove2.me/submissions/bc6e8d5c-8221-4b5c-a5fa-692f84bfdfe4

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
import Theorems.hex_86.hex_18.Thm_LiCriterion_completedRiemannZeta_ne_zero_of_one_lt_re
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_59.hex_19.Thm_XiZeros_xi_eq_half_s_sm1_Lambda
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) : riemannXi s ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    have : (1 : ℝ) < 0 := by simpa [h] using hs
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hs' := hs
    simp [h] at hs'
  have hLambda : completedRiemannZeta s ≠ 0 := completedRiemannZeta_ne_zero_of_one_lt_re hs
  have hxi :
      riemannXi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
    simpa [LiCriterion.riemannXi, XiZeros.riemannXi] using
      (XiZeros.xi_eq_half_s_sm1_Lambda (s := s) hs0 hs1)
  -- All factors are nonzero on `Re(s) > 1`.
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hlin : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 := by
    have hs_sub_one : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have : ((1 / 2 : ℂ) * s) ≠ 0 := mul_ne_zero hhalf hs0
    simpa [mul_assoc] using mul_ne_zero this hs_sub_one
  have : (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s ≠ 0 := by
    simpa [mul_assoc] using mul_ne_zero hlin hLambda
  simpa [hxi] using this
end LiCriterion
