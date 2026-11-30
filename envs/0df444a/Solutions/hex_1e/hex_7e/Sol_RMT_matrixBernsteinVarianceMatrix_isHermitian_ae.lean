-- Prove2me | solution 1 for RMT.matrixBernsteinVarianceMatrix_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:21.199479+00:00
-- url     : https://prove2.me/submissions/7ce5edb2-5d61-4767-8722-a5d8a580247a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_a7.hex_a0.Thm_RMT_matrixBernsteinVarianceSummand_integral_isHermitian
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (matrixBernsteinVarianceMatrix μ X).IsHermitian := by
  classical
  let f : Fin N → Matrix (Fin n) (Fin n) ℝ := fun i => ∫ ω, (X i ω) ^ 2 ∂μ
  have hf : ∀ i, (f i).IsHermitian := fun i =>
    matrixBernsteinVarianceSummand_integral_isHermitian i
      (h_square_integrable i) (hX_symmetric i)
  have hsum : ∀ s : Finset (Fin N), (Finset.sum s f).IsHermitian := by
    intro s
    refine Finset.induction_on s ?base ?step
    · simp [f]
    · intro i s his hs
      rw [Finset.sum_insert his]
      exact (hf i).add hs
  simpa [matrixBernsteinVarianceMatrix, f] using hsum Finset.univ
end RMT
