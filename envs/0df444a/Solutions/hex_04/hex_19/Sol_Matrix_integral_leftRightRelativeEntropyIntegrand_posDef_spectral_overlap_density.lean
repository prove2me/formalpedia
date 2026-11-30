-- Prove2me | solution 1 for Matrix.integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:35.869785+00:00
-- url     : https://prove2.me/submissions/f39ab143-15c9-4aac-b6e6-cc4afb70d414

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
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_15.hex_4c.Thm_Matrix_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap
import Theorems.hex_99.hex_38.Thm_Matrix_real_relativeEntropy_integral_representation
import Theorems.hex_2d.hex_41.Thm_Matrix_real_relativeEntropy_integrand_integrableOn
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
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j,
        (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
  intro U V d e C
  let f : n → n → ℝ → ℝ :=
    fun i j t => (C i j) ^ 2 *
      (((d i - e j) ^ 2 * t) / ((d i + t * e j) * (1 + t) ^ 2))
  have hd : ∀ i, 0 < d i := by
    intro i
    simpa [d, U] using hA.eigenvalues_pos i
  have he : ∀ j, 0 < e j := by
    intro j
    simpa [e, V] using hB.eigenvalues_pos j
  calc
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
      ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, f i j t := by
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro t ht
        change (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
          ∑ i, ∑ j, f i j t
        have hoverlap :
            leftRightRelativeEntropyIntegrand t A B =
              ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j)) := by
          simpa [U, V, d, e, C] using
            leftRightRelativeEntropyIntegrand_posDef_spectral_overlap hA hB (le_of_lt ht)
        rw [hoverlap]
        simp only [f]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hden₁ : d i + t * e j ≠ 0 := by
          exact (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg (le_of_lt ht) (le_of_lt (he j)))).ne'
        have hden₂ : (1 + t) ^ 2 ≠ 0 := by
          have h1t_pos : 0 < 1 + t := by linarith [show 0 < t from ht]
          have h1t : 1 + t ≠ 0 := h1t_pos.ne'
          exact pow_ne_zero 2 h1t
        field_simp [hden₁, hden₂]
    _ = ∑ i, ∫ t in Set.Ioi (0 : ℝ), ∑ j, f i j t := by
      rw [integral_finsetSum]
      intro i hi
      exact integrable_finsetSum Finset.univ fun j hj =>
        (real_relativeEntropy_integrand_integrableOn
          (a := d i) (b := e j) (hd i) (he j)).const_mul ((C i j) ^ 2)
    _ = ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), f i j t := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [integral_finsetSum]
      intro j hj
      exact (real_relativeEntropy_integrand_integrableOn
        (a := d i) (b := e j) (hd i) (he j)).const_mul ((C i j) ^ 2)
    _ = ∑ i, ∑ j,
        (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [f, integral_const_mul,
        real_relativeEntropy_integral_representation (a := d i) (b := e j) (hd i) (he j)]
end Matrix
