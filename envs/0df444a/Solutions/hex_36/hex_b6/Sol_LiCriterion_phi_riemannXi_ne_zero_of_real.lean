-- Prove2me | solution 1 for LiCriterion.phi_riemannXi_ne_zero_of_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:43.627412+00:00
-- url     : https://prove2.me/submissions/fc58b57a-3b10-4429-b753-777738175daf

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
import Theorems.hex_10.hex_06.Thm_LiCriterion_riemannXi_ne_zero_of_one_lt_re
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
    phi riemannXi (r : ℂ) ≠ 0 := by
  by_cases hrz : r = 0
  · subst hrz
    simp [phi, riemannXi]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hden_pos : 0 < (1 : ℝ) - r := by linarith
    have hden_lt_one : (1 : ℝ) - r < 1 := sub_lt_self 1 hrpos
    have hs_real : (1 : ℝ) < 1 / ((1 : ℝ) - r) := one_lt_one_div hden_pos hden_lt_one
    have hdiv :
        (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by
      simp [Complex.ofReal_sub]
    have hs_re : (1 : ℝ) < ((1 : ℂ) / (1 - (r : ℂ))).re := by
      have hre : ((1 : ℂ) / (1 - (r : ℂ))).re = (1 / (1 - r) : ℝ) := by
        calc
          ((1 : ℂ) / (1 - (r : ℂ))).re = (((1 / (1 - r) : ℝ) : ℂ)).re := by
            exact congrArg Complex.re hdiv
          _ = (1 / (1 - r) : ℝ) := Complex.ofReal_re _
      -- Rewrite via `hre` *before* simp unfolds `re` of a division.
      rw [hre]
      simpa [one_div] using hs_real
    have : riemannXi ((1 : ℂ) / (1 - (r : ℂ))) ≠ 0 := riemannXi_ne_zero_of_one_lt_re hs_re
    simpa [phi] using this
end LiCriterion
