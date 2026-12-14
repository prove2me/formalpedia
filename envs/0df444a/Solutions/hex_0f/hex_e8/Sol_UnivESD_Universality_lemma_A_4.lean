-- Prove2me | solution 1 for UnivESD.Universality.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:48:17.871963+00:00
-- url     : https://prove2.me/submissions/71563fe8-e67f-4097-905b-c7344037530f

import Mathlib
import Definitions.hex_38.hex_ee.Def_UnivESD_Universality_Basic
import Definitions.hex_f9.hex_2b.Def_UnivESD_Universality_Model

open MeasureTheory Filter Topology

open UnivESD.Universality

set_option autoImplicit false

namespace P2M_0fe83203

open Module InnerProductSpace Polynomial
open scoped Matrix

/-- The distance to a subspace is the norm of the orthogonal residual. -/
lemma infDist_eq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    Metric.infDist x (K : Set E) = ‖x - K.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf, Submodule.starProjection_minimal]
  simp [dist_eq_norm]

/-- For an invertible Hermitian matrix, the sum of the inverse eigenvalues is the trace of the
inverse. -/
lemma sum_inv_eigenvalues {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.IsHermitian)
    (hdet : IsUnit G.det) :
    ((∑ j, (hG.eigenvalues j)⁻¹ : ℝ) : ℂ) = (G⁻¹).trace := by
  classical
  set U : Matrix (Fin m) (Fin m) ℂ := (hG.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) with hU
  have hspec : G = U * Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) * star U := by
    have := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hne : ∀ j, hG.eigenvalues j ≠ 0 := by
    intro j hj
    rw [hG.det_eq_prod_eigenvalues, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])] at hdet
    exact not_isUnit_zero hdet
  set D' : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun j => ((hG.eigenvalues j : ℂ))⁻¹)
    with hD'
  have hinv : G⁻¹ = U * D' * star U := by
    apply Matrix.inv_eq_right_inv
    rw [hspec]
    simp only [mul_assoc]
    rw [← mul_assoc (star U) U, hUU, Matrix.one_mul, ← mul_assoc _ D' (star U), hD',
      Matrix.diagonal_mul_diagonal]
    have : (fun j => (RCLike.ofReal ∘ hG.eigenvalues) j * ((hG.eigenvalues j : ℂ))⁻¹) =
        fun _ => (1 : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hne j))
    rw [this, Matrix.diagonal_one, Matrix.one_mul, hUU']
  rw [hinv, Matrix.trace_mul_comm, ← mul_assoc, hUU, Matrix.one_mul, hD', Matrix.trace_diagonal]
  push_cast
  rfl

/-- The dual vectors of the rows: `G = A Aᴴ` has a right inverse `Cᴴ` whose trace is
`∑ dist(X_j, W_j)⁻²`. -/
lemma gram_right_inv {n' n : ℕ} (A : Matrix (Fin n') (Fin n) ℂ)
    (hA : LinearIndependent ℂ (UnivESD.Universality.row A)) :
    ∃ C : Matrix (Fin n') (Fin n') ℂ, A * Aᴴ * Cᴴ = 1 ∧
      C.trace = ((∑ j : Fin n', (Metric.infDist (UnivESD.Universality.row A j)
        (otherSpan A j : Set (EuclideanSpace ℂ (Fin n))) ^ 2)⁻¹ : ℝ) : ℂ) := by
  classical
  set X := UnivESD.Universality.row A with hX
  set K : Fin n' → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun j => otherSpan A j with hK
  set p : Fin n' → EuclideanSpace ℂ (Fin n) := fun j => X j - (K j).starProjection (X j) with hp
  have hpK : ∀ j, p j ∈ (K j)ᗮ := fun j => Submodule.sub_starProjection_mem_orthogonal (X j)
  have hXK : ∀ i j, i ≠ j → X i ∈ K j := fun i j hij => Submodule.subset_span ⟨i, hij, rfl⟩
  have hPK : ∀ j, (K j).starProjection (X j) ∈ K j := fun j =>
    Submodule.starProjection_apply_mem _ _
  have hinner_ne : ∀ i j, i ≠ j → inner ℂ (p j) (X i) = 0 := fun i j hij =>
    Submodule.inner_left_of_mem_orthogonal (hXK i j hij) (hpK j)
  have hinner_eq : ∀ j, inner ℂ (p j) (X j) = ((‖p j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    have hsplit : X j = p j + (K j).starProjection (X j) := by simp [p]
    calc inner ℂ (p j) (X j) = inner ℂ (p j) (p j + (K j).starProjection (X j)) := by
          rw [← hsplit]
      _ = ((‖p j‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal (hPK j) (hpK j), add_zero,
            inner_self_eq_norm_sq_to_K]
          push_cast; rfl
  have hp0 : ∀ j, p j ≠ 0 := by
    intro j hj
    have hmem : X j ∈ K j := by
      have h1 : X j = (K j).starProjection (X j) := by
        have h2 : X j - (K j).starProjection (X j) = 0 := hj
        exact sub_eq_zero.1 h2
      rw [h1]; exact hPK j
    exact hA.notMem_span_image (s := {i | i ≠ j}) (x := j) (by simp) hmem
  have hpspan : ∀ j, p j ∈ Submodule.span ℂ (Set.range X) := by
    intro j
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact Submodule.span_mono (Set.image_subset_range _ _) (hPK j)
  have hdist : ∀ j, Metric.infDist (X j) (K j : Set _) = ‖p j‖ := fun j =>
    infDist_eq_norm (K j) (X j)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).1 (hpspan j)
  set s : Fin n' → ℂ := fun j => (((‖p j‖ ^ 2)⁻¹ : ℝ) : ℂ) with hs
  set V : Matrix (Fin n') (Fin n) ℂ := Matrix.of fun j => WithLp.ofLp (s j • p j) with hV
  set C : Matrix (Fin n') (Fin n') ℂ := Matrix.of fun j i => s j * c j i with hC
  have hVC : V = C * A := by
    ext j k
    simp only [V, C, Matrix.of_apply, Matrix.mul_apply]
    rw [← hc j]
    simp [X, UnivESD.Universality.row, Finset.mul_sum, mul_assoc]
  have hAV : A * Vᴴ = 1 := by
    ext i j
    rw [← inner_matrix_row_row V A j i]
    have hVj : WithLp.toLp 2 (V j) = s j • p j := rfl
    have hAi : WithLp.toLp 2 (A i) = X i := rfl
    rw [hVj, hAi, inner_smul_left]
    by_cases hij : i = j
    · subst hij
      rw [hinner_eq, Matrix.one_apply_eq]
      have hpn : (‖p i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hp0 i)
      simp only [s, Complex.conj_ofReal]
      push_cast
      field_simp
    · rw [hinner_ne i j hij, mul_zero, Matrix.one_apply_ne hij]
  refine ⟨C, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← hVC, hAV]
  · have hVV : V * Vᴴ = C := by
      have : V * Vᴴ = C * (A * Vᴴ) := by rw [← Matrix.mul_assoc, ← hVC]
      rw [this, hAV, Matrix.mul_one]
    rw [← hVV, Matrix.trace]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply]
    rw [← inner_matrix_row_row V V j j]
    have hVj : WithLp.toLp 2 (V j) = s j • p j := rfl
    rw [hVj, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hdist j]
    have hpn : (‖p j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hp0 j)
    simp only [s, Complex.conj_ofReal]
    push_cast
    field_simp
    rfl

/-- The left-hand side equals the sum of inverse eigenvalues of `A Aᴴ`. -/
lemma lhs_eq {n' n : ℕ} (hn : n' ≤ n) (A : Matrix (Fin n') (Fin n) ℂ) (hA : A.rank = n') :
    ∑ j ∈ Finset.Icc 1 n', (singVal A j ^ 2)⁻¹ =
      ∑ j, ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues j)⁻¹ := by
  classical
  set T := Matrix.toEuclideanLin A with hTdef
  have hn0 : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hT := T.isSymmetric_adjoint_comp_self
  have hrange : finrank ℂ (LinearMap.range T) = n' := by
    have := Matrix.rank_eq_finrank_range_toLin A (PiLp.basisFun 2 ℂ (Fin n'))
      (PiLp.basisFun 2 ℂ (Fin n))
    rw [hA] at this
    exact this.symm
  have step1 : ∑ j ∈ Finset.Icc 1 n', (singVal A j ^ 2)⁻¹ =
      ∑ i : Fin n, (hT.eigenvalues hn0 i)⁻¹ := by
    have e1 : ∑ j ∈ Finset.Icc 1 n', (singVal A j ^ 2)⁻¹ =
        ∑ i ∈ Finset.range n', (T.singularValues i ^ 2)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [singVal, T]
    have e2 : ∑ i ∈ Finset.range n', (T.singularValues i ^ 2)⁻¹ =
        ∑ i ∈ Finset.range n, (T.singularValues i ^ 2)⁻¹ := by
      apply Finset.sum_subset (Finset.range_subset_range.2 hn)
      intro i hi hi'
      simp only [Finset.mem_range, not_lt] at hi hi'
      rw [T.singularValues_eq_zero_iff_le_finrank_range.2 (by rw [hrange]; exact hi')]
      simp
    rw [e1, e2, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T.sq_singularValues_fin hn0 i]
  have step2 : ∑ i : Fin n, (hT.eigenvalues hn0 i)⁻¹ =
      ((LinearMap.adjoint T ∘ₗ T).charpoly.roots.map (fun z : ℂ => (RCLike.re z)⁻¹)).sum := by
    rw [hT.roots_charpoly_eq_eigenvalues hn0]
    simp [Function.comp_def, Finset.sum_eq_multiset_sum]
  have step3 : (LinearMap.adjoint T ∘ₗ T).charpoly = (Aᴴ * A).charpoly := by
    rw [hTdef, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      Matrix.toLpLin_eq_toLin, Matrix.charpoly_toLin]
  have step4 : (Aᴴ * A).charpoly = X ^ (n - n') * (A * Aᴴ).charpoly := by
    have := Matrix.charpoly_mul_comm_of_le Aᴴ A (by simp [hn])
    simpa using this
  have hne : (X ^ (n - n') * (A * Aᴴ).charpoly : ℂ[X]) ≠ 0 :=
    ((Polynomial.monic_X_pow _).mul (Matrix.charpoly_monic _)).ne_zero
  rw [step1, step2, step3, step4, Polynomial.roots_mul hne, Polynomial.roots_X_pow,
    (Matrix.isHermitian_mul_conjTranspose_self A).roots_charpoly_eq_eigenvalues]
  simp [Function.comp_def, Finset.sum_eq_multiset_sum, Multiset.map_nsmul, Multiset.sum_nsmul]

lemma linIndep_row {n' n : ℕ} (A : Matrix (Fin n') (Fin n) ℂ) (hA : A.rank = n') :
    LinearIndependent ℂ (UnivESD.Universality.row A) := by
  have h1 : LinearIndependent ℂ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hA]
  exact h1.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap (LinearEquiv.ker _)

end P2M_0fe83203

open scoped Matrix in
open P2M_0fe83203 in
theorem solution (n' n : ℕ) (hn' : 1 ≤ n') (hn : n' ≤ n) (A : Matrix (Fin n') (Fin n) ℂ)
    (hA : A.rank = n') :
    ∑ j ∈ Finset.Icc 1 n', (singVal A j ^ 2)⁻¹ =
      ∑ j : Fin n', (Metric.infDist (row A j)
        (otherSpan A j : Set (EuclideanSpace ℂ (Fin n))) ^ 2)⁻¹ := by
  obtain ⟨C, hC, htr⟩ := gram_right_inv A (linIndep_row A hA)
  have hG := Matrix.isHermitian_mul_conjTranspose_self A
  have hdet : IsUnit (A * Aᴴ).det := Matrix.isUnit_det_of_right_inverse hC
  have hinv : (A * Aᴴ)⁻¹ = Cᴴ := Matrix.inv_eq_right_inv hC
  have key := sum_inv_eigenvalues (A * Aᴴ) hG hdet
  rw [hinv, Matrix.trace_conjTranspose, htr, Complex.star_def, Complex.conj_ofReal] at key
  rw [lhs_eq hn A hA]
  exact_mod_cast key
