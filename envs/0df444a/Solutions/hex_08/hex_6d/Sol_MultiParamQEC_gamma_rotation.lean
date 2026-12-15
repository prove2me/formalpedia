-- Prove2me | solution 1 for MultiParamQEC.gamma_rotation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:05:26.887662+00:00
-- url     : https://prove2.me/submissions/e8c5a027-8a39-431f-b135-74c453e813ac

import Mathlib
import Definitions.hex_4f.hex_bb.Def_MultiParamQEC_SDP

open scoped ComplexOrder Matrix Kronecker

open MultiParamQEC

open scoped MatrixOrder in
lemma polar_aux {P : ℕ} (M : Matrix (Fin P) (Fin P) ℝ) (hM : M.det ≠ 0) :
    ∃ O : Matrix (Fin P) (Fin P) ℝ, Oᵀ * O = 1 ∧ (O * M).PosSemidef := by
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  set H := Mᵀ * M with hHdef
  have hH : H.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set S := CFC.sqrt H with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hST : Sᵀ = S := by
    have := hS.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨S * M⁻¹, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hST, Matrix.transpose_nonsing_inv]
    have hUT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
    calc (Mᵀ)⁻¹ * S * (S * M⁻¹) = (Mᵀ)⁻¹ * (S * S) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((Mᵀ)⁻¹ * Mᵀ) * (M * M⁻¹) := by rw [hSS, hHdef]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hUT, Matrix.mul_nonsing_inv _ hU, one_mul]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]; exact hS

lemma refRot_mul_transpose {P : ℕ} (O : Matrix (Fin P) (Fin P) ℝ) (hO : Oᵀ * O = 1) :
    refRotation O * (refRotation O)ᵀ = 1 := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hOij : ∀ i j, ∑ m, O i m * O j m = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hO' i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext k l
  refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) l <;>
    simp [refRotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hOij]
  all_goals exact fun h => Fin.succ_ne_zero _ h.symm

theorem solution {d P m r : ℕ} (G : Fin P → Matrix (Fin d) (Fin d) ℂ)
    (S : Fin m → Matrix (Fin d) (Fin d) ℂ) (R : Fin r → Matrix (Fin d) (Fin d) ℂ)
    (W : Matrix (Fin P) (Fin P) ℝ) (hW : W.PosDef)
    (Rw : Matrix (Fin P) (Fin P) ℝ) (hRw : Rw.PosSemidef) (hRw2 : Rw * Rw = W⁻¹)
    (GR : Fin P → Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ)
    (B : Fin r → Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ) (ν : Fin m → ℝ)
    (hfeas : IsCodeFeasible G S R GR B ν) (hΓ : (gammaMatrix GR).det ≠ 0) :
    ∃ O : Matrix (Fin P) (Fin P) ℝ, Oᵀ * O = 1 ∧
      IsCodeFeasible G S R (fun i => rotateRef O (GR i)) (fun i => rotateRef O (B i)) ν ∧
      gammaMatrix (fun i => rotateRef O (GR i)) = O * gammaMatrix GR ∧
      (O * gammaMatrix GR * Rw).PosSemidef ∧
      (W * ((O * gammaMatrix GR)ᵀ * (O * gammaMatrix GR))⁻¹).trace =
        (W * ((gammaMatrix GR)ᵀ * gammaMatrix GR)⁻¹).trace := by
  classical
  have hWdet : W.det ≠ 0 := hW.det_pos.ne'
  have hRwdet : Rw.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hRw2
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_nonsing_inv] at this
    exact (inv_ne_zero hWdet) (by simpa [Ring.inverse_eq_inv'] using this.symm)
  obtain ⟨O, hO, hOpos⟩ := polar_aux (gammaMatrix GR * Rw) (by
    rw [Matrix.det_mul]; exact mul_ne_zero hΓ hRwdet)
  set Rc : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ := (refRotation O).map (fun x : ℝ => (x : ℂ))
    with hRcdef
  have hRR : Rc * Rcᵀ = 1 := by
    ext k l
    have h := congrFun (congrFun (refRot_mul_transpose O hO) k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp only [hRcdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply]
    rw [← Complex.ofReal_inj] at h
    push_cast at h
    rw [h]; split_ifs <;> simp
  have hRcH : Rcᴴ = Rcᵀ := by
    ext k l; simp [hRcdef, Matrix.conjTranspose_apply]
  have hrot : ∀ A, rotateRef O A = Rc * A * Rcᵀ := fun A => rfl
  have hherm : ∀ A : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ, A.IsHermitian →
      (rotateRef O A).IsHermitian := by
    intro A hA
    rw [hrot, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq,
      ← hRcH, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨O, hO, ⟨fun i => hherm _ (hfeas.1 i), fun i => hherm _ (hfeas.2.1 i), ?_⟩, ?_, ?_, ?_⟩
  · set K : Matrix (Fin (P + 1) × Fin d) (Fin (P + 1) × Fin d) ℂ :=
      Rc ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) with hK
    have hKH : Kᴴ = Rcᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hK, Matrix.conjTranspose_kronecker, hRcH, Matrix.conjTranspose_one]
    have hconj : ∀ (X : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ) (Y : Matrix (Fin d) (Fin d) ℂ),
        K * (X ⊗ₖ Y) * Kᴴ = (Rc * X * Rcᵀ) ⊗ₖ Y := by
      intro X Y
      rw [hKH, hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    have hQ : qMatrix G S R (fun i => rotateRef O (GR i)) (fun i => rotateRef O (B i)) ν =
        K * qMatrix G S R GR B ν * Kᴴ := by
      simp only [qMatrix, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, hconj, Matrix.mul_one, hRR, hrot,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hQ]
    exact hfeas.2.2.mul_mul_conjTranspose_same K
  · ext i j
    simp [gammaMatrix, hrot, hRcdef, refRotation, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply]
  · rw [Matrix.mul_assoc]; exact hOpos
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]
