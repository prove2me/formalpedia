-- Prove2me | solution 1 for Matrix.traceMatrixRelativeEntropy_jointConvex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:02.986833+00:00
-- url     : https://prove2.me/submissions/be0f1b24-4087-4333-aa24-8fde569bc620

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_1c.hex_c4.Thm_Matrix_positiveDefiniteSymmetricMatrices_convex
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_25.hex_79.Thm_Matrix_leftRightRelativeEntropyIntegrand_jointConvex
import Theorems.hex_5a.hex_6a.Thm_Matrix_integrableOn_leftRightRelativeEntropyIntegrand_posDef_density
import Theorems.hex_52.hex_d2.Thm_Matrix_traceMatrixRelativeEntropy_leftRight_integral_representation
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let A := a • A₁ + b • A₂
    let B := a • B₁ + b • B₂
    traceMatrixRelativeEntropy A B ≤
      a * traceMatrixRelativeEntropy A₁ B₁ +
        b * traceMatrixRelativeEntropy A₂ B₂ := by
  intro A B
  have hA : A.PosDef :=
    positiveDefiniteSymmetricMatrices_convex hA₁ hA₂ ha hb hab
  have hB : B.PosDef :=
    positiveDefiniteSymmetricMatrices_convex hB₁ hB₂ ha hb hab
  let s : Set ℝ := Set.Ioi (0 : ℝ)
  let g : Matrix n n ℝ → Matrix n n ℝ → ℝ → ℝ :=
    fun A B t => (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B
  have hrepr := traceMatrixRelativeEntropy_leftRight_integral_representation hA hB
  have hrepr₁ := traceMatrixRelativeEntropy_leftRight_integral_representation hA₁ hB₁
  have hrepr₂ := traceMatrixRelativeEntropy_leftRight_integral_representation hA₂ hB₂
  have hg_int : Integrable (fun t => g A B t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA hB
  have hg₁_int : Integrable (fun t => g A₁ B₁ t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA₁ hB₁
  have hg₂_int : Integrable (fun t => g A₂ B₂ t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA₂ hB₂
  have hrhs_int : Integrable
      (fun t => a * g A₁ B₁ t + b * g A₂ B₂ t) (volume.restrict s) :=
    (hg₁_int.const_mul a).add (hg₂_int.const_mul b)
  have hpoint :
      g A B ≤ᵐ[volume.restrict s] fun t => a * g A₁ B₁ t + b * g A₂ B₂ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hdensity : 0 ≤ t / (1 + t) ^ 2 :=
      div_nonneg (le_of_lt ht) (sq_nonneg (1 + t))
    have hconv :=
      leftRightRelativeEntropyIntegrand_jointConvex (n := n)
        hA₁ hA₂ hB₁ hB₂ (t := t) (le_of_lt ht) (a := a) (b := b) ha hb hab
    change
      (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B ≤
        a * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₁ B₁) +
          b * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₂ B₂)
    calc
      (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B ≤
          (t / (1 + t) ^ 2) *
            (a * leftRightRelativeEntropyIntegrand t A₁ B₁ +
              b * leftRightRelativeEntropyIntegrand t A₂ B₂) := by
        exact mul_le_mul_of_nonneg_left (by simpa [A, B] using hconv) hdensity
      _ = a * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₁ B₁) +
          b * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₂ B₂) := by
        ring
  have hint_le :
      (∫ t in s, g A B t) ≤
        ∫ t in s, a * g A₁ B₁ t + b * g A₂ B₂ t :=
    setIntegral_mono_ae_restrict hg_int hrhs_int hpoint
  have hrhs_integral :
      (∫ t in s, a * g A₁ B₁ t + b * g A₂ B₂ t) =
        a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t) := by
    rw [integral_add (hg₁_int.const_mul a) (hg₂_int.const_mul b)]
    simp [integral_const_mul]
  have hint_le' :
      (∫ t in s, g A B t) ≤
        a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t) := by
    rw [hrhs_integral] at hint_le
    exact hint_le
  have htrace_affine :
      trace (A - B) =
        a * trace (A₁ - B₁) + b * trace (A₂ - B₂) := by
    simp [A, B, sub_eq_add_neg, trace_add, trace_smul, mul_add]
    ring
  calc
    traceMatrixRelativeEntropy A B =
        trace (A - B) + ∫ t in s, g A B t := by
      simpa [s, g] using hrepr
    _ ≤ trace (A - B) +
        (a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t)) := by
      exact add_le_add le_rfl hint_le'
    _ = a * (trace (A₁ - B₁) + ∫ t in s, g A₁ B₁ t) +
        b * (trace (A₂ - B₂) + ∫ t in s, g A₂ B₂ t) := by
      rw [htrace_affine]
      ring
    _ = a * traceMatrixRelativeEntropy A₁ B₁ +
        b * traceMatrixRelativeEntropy A₂ B₂ := by
      rw [show trace (A₁ - B₁) + ∫ t in s, g A₁ B₁ t =
          traceMatrixRelativeEntropy A₁ B₁ by simpa [s, g] using hrepr₁.symm]
      rw [show trace (A₂ - B₂) + ∫ t in s, g A₂ B₂ t =
          traceMatrixRelativeEntropy A₂ B₂ by simpa [s, g] using hrepr₂.symm]
end Matrix
