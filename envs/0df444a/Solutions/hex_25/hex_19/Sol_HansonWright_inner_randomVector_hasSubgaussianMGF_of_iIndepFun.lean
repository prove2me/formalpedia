-- Prove2me | solution 1 for HansonWright.inner_randomVector_hasSubgaussianMGF_of_iIndepFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:47.246611+00:00
-- url     : https://prove2.me/submissions/b48bfb2a-35c2-4a0e-b946-8f5df2c83841

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_10.hex_63.Thm_HansonWright_hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF (fun ω => inner ℝ v (randomVector X ω))
      ⟨K ^ 2 * ‖v‖ ^ 2, mul_nonneg (sq_nonneg K) (sq_nonneg ‖v‖)⟩ μ := by
  let cK : ℝ≥0 := Real.toNNReal (K ^ 2)
  have hcK : cK = (⟨K ^ 2, sq_nonneg K⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal (K ^ 2) (sq_nonneg K)
  have hX_subG' :
      ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (X i) cK μ := by
    intro i _
    rw [hcK]
    exact hX_subG i
  have hsum :=
    hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
      (μ := μ) h_indep (s := Finset.univ) hX_subG' (fun i => v i)
  have hsum_inner :
      HasSubgaussianMGF (fun ω => inner ℝ v (randomVector X ω))
        (∑ i ∈ (Finset.univ : Finset (Fin n)), Real.toNNReal (v i ^ 2) * cK) μ := by
    refine hsum.congr (ae_of_all _ fun ω => ?_)
    change (∑ i : Fin n, v i * X i ω) = inner ℝ v (randomVector X ω)
    rw [PiLp.inner_apply]
    simp only [randomVector_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hparam :
      (((∑ i ∈ (Finset.univ : Finset (Fin n)), Real.toNNReal (v i ^ 2) * cK) : ℝ≥0) :
          ℝ) ≤ K ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [cK, NNReal.coe_sum, NNReal.coe_mul]
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.coe_toNNReal (v i ^ 2) (sq_nonneg (v i)),
      Real.coe_toNNReal (K ^ 2) (sq_nonneg K)]
    ring
  exact hasSubgaussianMGF_mono_param hsum_inner hparam
end HansonWright
