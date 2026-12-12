-- Prove2me | solution 1 for HKOT23.FiniteSampler.embedded_tensor_op_norm
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:30:11.551738+00:00
-- url     : https://prove2.me/submissions/d0025c50-0c4e-42bf-abf2-04eab9b904ef

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker

private theorem kright {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) : ‖A ⊗ₖ (1 : Matrix J J ℂ)‖ ≤ ‖A‖ := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply opNorm_le_bound _ (norm_nonneg A)
  intro x
  let slice (j : J) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => x (i,j))
  let T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have E (i : I) (j : J) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix J J ℂ)) x).ofLp (i,j) = (T (slice j)).ofLp i := by
    change (∑ q : I × J, (A ⊗ₖ (1 : Matrix J J ℂ)) (i,j) q * x q) =
      ∑ i', A i i' * x (i',j)
    rw [Fintype.sum_prod_type]
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul]
  have H (j : J) : ‖T (slice j)‖ ≤ ‖A‖*‖slice j‖ :=
    (T.le_opNorm _).trans_eq (by rw [Matrix.l2_opNorm_toEuclideanCLM])
  have sqL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix J J ℂ)) x‖^2 =
      ∑ j : J, ‖T (slice j)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,E]
    exact Finset.sum_comm
  have sqR : ‖x‖^2 = ∑ j : J, ‖slice j‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,slice]
    exact Finset.sum_comm
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sqL,mul_pow,sqR,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (H j) 2).trans_eq (mul_pow ..))


private theorem reindex_le {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    (e : I ≃ X) (A : Matrix I I ℂ) : ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let S := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A)
  change ‖S‖ ≤ ‖T‖
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  have H : S x = F (T (F.symm x)) := by
    apply WithLp.ofLp_injective 2
    funext j
    rw [Matrix.ofLp_toEuclideanCLM]
    change ((Matrix.reindex e e A) *ᵥ x.ofLp) j =
      (A *ᵥ (F.symm x).ofLp) (e.symm j)
    simp only [Matrix.mulVec, dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply]
    apply Fintype.sum_equiv e.symm
    intro i
    congr 1
    simp only [F,LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft',Equiv.symm_symm,
      Equiv.apply_symm_apply]
    change x i = x (e (e.symm i))
    rw [Equiv.apply_symm_apply]
  rw [H,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (F.symm x)

theorem solution {I J X : Type*}
    [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (e : I × J ≃ X) (A : Matrix I I ℂ) :
    ‖Matrix.reindex e e (A ⊗ₖ (1 : Matrix J J ℂ))‖ ≤ ‖A‖ :=
  (reindex_le e _).trans (kright A)
