-- Prove2me | solution 1 for LiCriterion.analyticAt_logDeriv_phi_riemannXi_of_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:29.621856+00:00
-- url     : https://prove2.me/submissions/8ef5c81e-7c6b-46bc-aeab-ce51aa3dc9ed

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
import Theorems.hex_7c.hex_dd.Thm_LiCriterion_phi_analytic
import Theorems.hex_36.hex_b6.Thm_LiCriterion_phi_riemannXi_ne_zero_of_real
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
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AnalyticAt ℂ (_root_.logDeriv (phi riemannXi)) (r : ℂ) := by
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    -- `‖(r : ℂ)‖ = |r| = r` for `r ≥ 0`.
    have : ‖(r : ℂ)‖ = |r| := by exact RCLike.norm_ofReal (K := ℂ) r
    simpa [this, abs_of_nonneg hr0] using hr1
  have hphi : AnalyticAt ℂ (phi riemannXi) (r : ℂ) := phi_analytic xi_entire hrnorm
  have hphi_ne : phi riemannXi (r : ℂ) ≠ 0 := phi_riemannXi_ne_zero_of_real hr0 hr1
  have hderiv : AnalyticAt ℂ (deriv (phi riemannXi)) (r : ℂ) := hphi.deriv
  -- `logDeriv f = deriv f / f` as a pointwise quotient.
  simpa [_root_.logDeriv] using hderiv.div hphi hphi_ne
end LiCriterion
