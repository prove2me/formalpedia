-- Prove2me | solution 1 for LiCriterion.taylorCoeff_riemannXi_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:38.12131+00:00
-- url     : https://prove2.me/submissions/3f924336-49e4-4a2a-a664-e1ba5a934bb7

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
import Theorems.hex_d2.hex_59.Thm_LiCriterion_logDeriv_phi_riemannXi_conj
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_54.hex_e9.Thm_LiCriterion_conj_iteratedDeriv_zero_of_conj_invariant
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (n : ℕ) :
    conj (taylorCoeff riemannXi n) = taylorCoeff riemannXi n := by
  classical
  unfold taylorCoeff
  have hlog :
      ∀ z : ℂ,
        LiCriterion.logDeriv (phi riemannXi) (conj z)
          = conj (LiCriterion.logDeriv (phi riemannXi) z) :=
    logDeriv_phi_riemannXi_conj
  have h0 :
      conj ((deriv^[n] (LiCriterion.logDeriv (phi riemannXi))) 0)
        = (deriv^[n] (LiCriterion.logDeriv (phi riemannXi))) 0 := by
    simpa using
      (conj_iteratedDeriv_zero_of_conj_invariant
        (f := LiCriterion.logDeriv (phi riemannXi)) hlog n)
  have hfac : conj (n.factorial : ℂ) = (n.factorial : ℂ) := by
    simp
  calc
    conj ((deriv^[n] (LiCriterion.logDeriv (phi riemannXi))) 0 / (n.factorial : ℂ))
        =
        conj ((deriv^[n] (LiCriterion.logDeriv (phi riemannXi))) 0) / conj (n.factorial : ℂ) := by
          simp
    _ = (deriv^[n] (LiCriterion.logDeriv (phi riemannXi))) 0 / (n.factorial : ℂ) := by
          simp [h0, hfac]
end LiCriterion
