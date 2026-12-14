-- Prove2me | solution 1 for UnivESD.Universality.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:20:52.72761+00:00
-- url     : https://prove2.me/submissions/2675ce80-836f-4f96-acb8-774ca474e3bb

import Mathlib
import Definitions.hex_38.hex_ee.Def_UnivESD_Universality_Basic
import Definitions.hex_f9.hex_2b.Def_UnivESD_Universality_Model

open MeasureTheory Filter Topology

open UnivESD.Universality

namespace P2M_052e04fd

open Module

/-- Schur triangularization: an orthonormal basis in which `T` is upper triangular. -/
theorem exists_tri (d : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    finrank ℂ E = d → ∀ T : E →ₗ[ℂ] E, ∃ b : OrthonormalBasis (Fin d) ℂ E,
      ∀ i j : Fin d, j < i → inner ℂ (b i) (T (b j)) = 0 := by
  induction d with
  | zero =>
    intro E _ _ _ hd T
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hd), fun i => i.elim0⟩
  | succ d ih =>
    intro E _ _ _ hd T
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hd
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (LinearMap.adjoint T)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hSv : LinearMap.adjoint T v = μ • v := hv.apply_eq_smul
    set u : E := ((‖v‖ : ℂ)⁻¹) • v with hu_def
    have hu1 : ‖u‖ = 1 := by
      rw [hu_def, norm_smul]
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      simp [this]
    have hSu : LinearMap.adjoint T u = μ • u := by
      rw [hu_def, map_smul, hSv, smul_comm]
    have hu0 : u ≠ 0 := by
      intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1
    set W : Submodule ℂ E := (Submodule.span ℂ {u})ᗮ with hW_def
    have memW : ∀ w : E, w ∈ W ↔ inner ℂ u w = 0 := fun w =>
      Submodule.mem_orthogonal_singleton_iff_inner_right
    have hTW : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      rw [memW] at hw ⊢
      rw [← LinearMap.adjoint_inner_left, hSu, inner_smul_left, hw, mul_zero]
    have : Fact (finrank ℂ E = d + 1) := ⟨hd⟩
    have hWd : finrank ℂ W = d := Submodule.finrank_orthogonal_span_singleton hu0
    obtain ⟨b', hb'⟩ := ih W hWd (T.restrict hTW)
    let f : Fin (d + 1) → E := fun i => Fin.lastCases (motive := fun _ => E) u (fun i => (b' i : E)) i
    have hf_last : f (Fin.last d) = u := Fin.lastCases_last
    have hf_cast : ∀ i : Fin d, f i.castSucc = b' i := fun i => Fin.lastCases_castSucc i
    have hon : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [hf_last, if_pos rfl, inner_self_eq_norm_sq_to_K, hu1]; simp
        | cast j =>
          rw [hf_last, hf_cast, if_neg (Fin.castSucc_lt_last j).ne']
          exact (memW _).1 (b' j).2
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [hf_last, hf_cast, if_neg (Fin.castSucc_lt_last i).ne]
          rw [← inner_conj_symm, (memW _).1 (b' i).2, map_zero]
        | cast j =>
          rw [hf_cast, hf_cast, ← Submodule.coe_inner]
          rw [orthonormal_iff_ite.1 b'.orthonormal i j]
          simp [Fin.castSucc_inj]
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) :=
      (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge
    refine ⟨OrthonormalBasis.mk hon hsp, ?_⟩
    intro i j hji
    simp only [OrthonormalBasis.coe_mk]
    induction j using Fin.lastCases with
    | last => exact absurd hji (not_lt.2 (Fin.le_last i))
    | cast j =>
      induction i using Fin.lastCases with
      | last =>
        rw [hf_last, hf_cast]
        exact (memW _).1 (hTW _ (b' j).2)
      | cast i =>
        rw [hf_cast, hf_cast]
        have := hb' i j (Fin.castSucc_lt_castSucc_iff.1 hji)
        rw [Submodule.coe_inner] at this
        simpa using this

/-- The Hilbert–Schmidt sum `∑ ‖T bᵢ‖²` in any orthonormal basis equals `∑ σⱼ²`. -/
theorem sum_norm_sq_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    ∑ i, ‖Matrix.toEuclideanLin A (b i)‖ ^ 2 = ∑ j ∈ Finset.Icc 1 n, singVal A j ^ 2 := by
  set T := Matrix.toEuclideanLin A with hT
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have h1 := T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues hn
  rw [LinearMap.trace_eq_sum_inner _ b] at h1
  have h2 : ∀ i, RCLike.re (inner ℂ (b i) ((LinearMap.adjoint T ∘ₗ T) (b i))) = ‖T (b i)‖ ^ 2 := by
    intro i
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq _
  simp only [map_sum, h2] at h1
  rw [h1]
  have h3 : ∑ j ∈ Finset.Icc 1 n, singVal A j ^ 2 = ∑ i : Fin n, T.singularValues i ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_range]
    simp [singVal, hT]
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.sq_singularValues_fin hn i]

theorem hs_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, ‖Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℂ j)‖ ^ 2 = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

open Matrix in
theorem trace_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * Aᴴ).trace = ((hsNormSq A : ℝ) : ℂ) := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj]
  rfl

theorem schur (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.charpoly.roots.map fun l => ‖l‖ ^ 2).sum ≤ ∑ j ∈ Finset.Icc 1 n, singVal A j ^ 2 := by
  set T := Matrix.toEuclideanLin A with hT
  obtain ⟨b, hb⟩ := exists_tri n (EuclideanSpace ℂ (Fin n)) finrank_euclideanSpace_fin T
  set M := LinearMap.toMatrix b.toBasis b.toBasis T with hM_def
  have hM : ∀ i j, M i j = inner ℂ (b i) (T (b j)) := by
    intro i j
    simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  have hup : M.IsUpperTriangular := by
    intro i j hij
    rw [hM]
    exact hb i j hij
  have hchar : A.charpoly = M.charpoly := by
    rw [hM_def, LinearMap.charpoly_toMatrix, hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.charpoly_toLin]
  rw [hchar, Matrix.charpoly_of_isUpperTriangular M hup]
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (M i i))) =
      ((Finset.univ.val.map fun i => M i i).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  rw [← sum_norm_sq_eq n A b]
  change ∑ i, ‖M i i‖ ^ 2 ≤ _
  apply Finset.sum_le_sum
  intro i _
  rw [hM]
  have h1 : ‖inner ℂ (b i) (T (b i))‖ ≤ ‖T (b i)‖ := by
    calc _ ≤ ‖b i‖ * ‖T (b i)‖ := norm_inner_le_norm _ _
      _ = ‖T (b i)‖ := by rw [b.orthonormal.1 i, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end P2M_052e04fd

open Matrix in
theorem solution (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.charpoly.roots.map fun l => ‖l‖ ^ 2).sum ≤ ∑ j ∈ Finset.Icc 1 n, singVal A j ^ 2 ∧
      (((∑ j ∈ Finset.Icc 1 n, singVal A j ^ 2 : ℝ)) : ℂ) = (A * Aᴴ).trace ∧
      (A * Aᴴ).trace = ((hsNormSq A : ℝ) : ℂ) := by
  refine ⟨P2M_052e04fd.schur n A, ?_, P2M_052e04fd.trace_eq n A⟩
  rw [P2M_052e04fd.trace_eq n A, ← P2M_052e04fd.sum_norm_sq_eq n A (EuclideanSpace.basisFun (Fin n) ℂ),
    P2M_052e04fd.hs_eq n A]
