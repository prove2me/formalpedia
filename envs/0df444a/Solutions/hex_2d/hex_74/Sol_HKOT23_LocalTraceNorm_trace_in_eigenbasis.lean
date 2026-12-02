-- Prove2me | solution 1 for HKOT23.LocalTraceNorm.trace_in_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:53.021324+00:00
-- url     : https://prove2.me/submissions/a79d0ef9-3085-4f5b-b40b-78e521516aab

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (A H : Matrix I I ℂ) (hH : H.IsHermitian) :
    A.trace=∑ i,inner ℂ (hH.eigenvectorBasis i)
      ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) A (hH.eigenvectorBasis i)) := by
  classical
  let W := hH.eigenvectorUnitary
  have hW : W.val*W.val.conjTranspose=1 := Matrix.mem_unitaryGroup_iff.mp W.property
  have ht : (W.val.conjTranspose*A*W.val).trace=A.trace := by
    rw [Matrix.trace_mul_cycle,hW,Matrix.one_mul]
  rw [← ht]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change star ((hH.eigenvectorBasis i).ofLp j)*A j k*(hH.eigenvectorBasis i).ofLp k=
    (A j k*(hH.eigenvectorBasis i).ofLp k)*star ((hH.eigenvectorBasis i).ofLp j)
  ring
