-- Prove2me | solution 1 for DerivativeChainPrefixLaws.partial_unitary_root_transport
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:15:15.154492+00:00
-- url     : https://prove2.me/submissions/96880199-e56b-4a85-b884-3d5d7d258417

import Mathlib
import Definitions.hex_03.hex_91.Def_DerivativeChainContinuation_CompressionGeometry
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_df.hex_68.Thm_DerivativeChainContinuation_constant_unitary_compression
import Theorems.hex_35.hex_f1.Thm_DerivativeChainContinuation_constant_unitary_tail_marginal
import Theorems.hex_53.hex_5b.Thm_DerivativeChainContinuation_exists_constant_first_schur
import Theorems.hex_dd.hex_55.Thm_DerivativeChainContinuation_pinned_schur_derivative_factorization
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Matrix
open scoped BigOperators

theorem unitary_column_normSq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ) (j : Fin n) :
    ∑ i, Complex.normSq (Q i j)=1 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j)
    (mem_unitaryGroup_iff'.mp hQ)
  simpa only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one,
    Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.one_apply,if_pos rfl,ite_true] using h

theorem unitary_diagonal_mean {n : ℕ} (a : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (∑ i, (Complex.normSq (Q i j):ℂ)*a i)=(Q.conjTranspose*diagonal a*Q) j j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.normSq_eq_conj_mul_self,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem unitary_tail_isometry (n : ℕ) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hQ : Q ∈ unitaryGroup (Fin (n+1)) ℂ) :
    (fun i j : Fin n => ∑ k,star (Q k i.succ)*Q k j.succ)=(1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  have H := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M i.succ j.succ)
    (mem_unitaryGroup_iff'.mp hQ)
  simpa only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fin.succ_inj] using H

theorem unitary_tail_projection (n : ℕ) (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hQ : Q ∈ unitaryGroup (Fin (n+1)) ℂ)
    (hfirst : ∀ i,Q i 0=((Real.sqrt (n+1:ℝ))⁻¹:ℂ)) :
    (fun i j : Fin (n+1) => ∑ k : Fin n,Q i k.succ*star (Q j k.succ))=
      centeringProjection (n+1) := by
  have hc : (((Real.sqrt (n+1:ℝ))⁻¹:ℂ)*star ((Real.sqrt (n+1:ℝ))⁻¹:ℂ))=(n+1:ℂ)⁻¹ := by
    simp only [Complex.star_def]
    rw [mul_comm,← Complex.normSq_eq_conj_mul_self]
    norm_cast
    simp only [Complex.normSq_eq_norm_sq,norm_inv,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  ext i j
  have H := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M i j)
    (mem_unitaryGroup_iff.mp hQ)
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,hfirst,hc] at H
  simp only [centeringProjection,Matrix.sub_apply,Matrix.of_apply]
  norm_num only [Nat.cast_add,Nat.cast_one]
  linear_combination H

theorem partial_unitary_root_transport (n : ℕ) (hn : 0<n) (a : Fin (n+1) → ℂ) :
    ∃ (b : Fin n → ℂ) (W : Matrix (Fin (n+1)) (Fin n) ℂ),
      monicDerivative (∏ i, (X-C (a i)))=(∏ j, (X-C (b j))) ∧
      W.conjTranspose*W=1 ∧ W*W.conjTranspose=centeringProjection (n+1) ∧
      (∀ j,∑ i,Complex.normSq (W i j)=1) ∧
      (∀ j,∑ i,(Complex.normSq (W i j):ℂ)*a i=b j) ∧
      (∀ i,(∑ j,(n:ℝ)⁻¹*Complex.normSq (W i j))=(n+1:ℝ)⁻¹) ∧
      (W.conjTranspose*diagonal a*W).IsUpperTriangular ∧
      (∀ j,b j=(W.conjTranspose*diagonal a*W) j j) := by
  obtain ⟨Q,hQ,hfirst,ht⟩ := exists_constant_first_schur n a
  let W : Matrix (Fin (n+1)) (Fin n) ℂ := fun i j => Q i j.succ
  have htail : W.conjTranspose*diagonal a*W=
      (Q.conjTranspose*diagonal a*Q).submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [W,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply]
  refine ⟨fun j => (Q.conjTranspose*diagonal a*Q) j.succ j.succ,W,
    pinned_schur_derivative_factorization n a Q hQ hfirst ht,?_,?_,?_,?_,?_,?_,?_⟩
  · exact unitary_tail_isometry n Q hQ
  · exact unitary_tail_projection n Q hQ hfirst
  · intro j; exact unitary_column_normSq_sum Q hQ j.succ
  · intro j; exact unitary_diagonal_mean a Q j.succ
  · intro i; exact constant_unitary_tail_marginal n hn Q hQ hfirst i
  · rw [htail]
    intro i j hji
    have H := ht (Fin.succ_lt_succ_iff.mpr hji)
    rw [constant_unitary_compression n a Q hQ hfirst] at H
    simpa [Fin.succ,Matrix.mul_apply,Matrix.diagonal_apply] using H
  · intro j
    rw [htail]
    rfl

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (hn : 0<n) (a : Fin (n+1) → ℂ) :
    ∃ (b : Fin n → ℂ) (W : Matrix (Fin (n+1)) (Fin n) ℂ),
      monicDerivative (∏ i, (X-C (a i)))=(∏ j, (X-C (b j))) ∧
      W.conjTranspose*W=1 ∧ W*W.conjTranspose=centeringProjection (n+1) ∧
      (∀ j,∑ i,Complex.normSq (W i j)=1) ∧
      (∀ j,∑ i,(Complex.normSq (W i j):ℂ)*a i=b j) ∧
      (∀ i,(∑ j,(n:ℝ)⁻¹*Complex.normSq (W i j))=(n+1:ℝ)⁻¹) ∧
      (W.conjTranspose*diagonal a*W).IsUpperTriangular ∧
      (∀ j,b j=(W.conjTranspose*diagonal a*W) j j) := by
  exact DerivativeChainPrefixLaws.partial_unitary_root_transport n hn a
