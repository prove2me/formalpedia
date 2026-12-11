-- Prove2me | solution 1 for KLTNuclear.RankRecovery.perturbation_display
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:39:20.455995+00:00
-- url     : https://prove2.me/submissions/1252be69-b0ae-4d89-9468-cc42bddbf399

import Definitions.hex_6e.hex_bb.Def_KLTNuclear_RankRecovery_Model

open KLTNuclear.RankRecovery
open MatrixCompletion
open scoped InnerProductSpace

noncomputable section

private abbrev RealVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def rightBasis {d e : ℕ} (T : RealVec d →ₗ[ℝ] RealVec e) :
    OrthonormalBasis (Fin d) ℝ (RealVec d) :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

private lemma norm_sq_in_rightBasis {d e : ℕ} (T : RealVec d →ₗ[ℝ] RealVec e)
    (x : RealVec d) :
    ‖T x‖ ^ 2 = ∑ i : Fin d, T.singularValues i ^ 2 * ((rightBasis T).repr x i) ^ 2 := by
  let b := rightBasis T
  have hinner : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ = ‖T x‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [← hinner, ← b.repr.inner_map_map, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change _ = T.singularValues i ^ 2 * (b.repr x i) ^ 2
  rw [show b.repr ((LinearMap.adjoint T ∘ₗ T) x) i =
      T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin i * b.repr x i from
    T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply _ x i,
    ← T.sq_singularValues_fin finrank_euclideanSpace_fin i]
  ring

private lemma norm_sq_in_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (RealVec d))
    (x : RealVec d) : ‖x‖ ^ 2 = ∑ i : Fin d, (b.repr x i) ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]

private lemma exists_common_vector {d : ℕ} (b c : OrthonormalBasis (Fin d) ℝ (RealVec d))
    (j : Fin d) : ∃ x : RealVec d, x ≠ 0 ∧ (∀ i > j, b.repr x i = 0) ∧
      (∀ i < j, c.repr x i = 0) := by
  classical
  -- Each index except j imposes one linear constraint, so the kernel is nonzero.
  let constraints : RealVec d →ₗ[ℝ] ({i : Fin d // i ≠ j} → ℝ) :=
    LinearMap.pi fun i =>
      if i.val < j then
        (EuclideanSpace.proj i.val).toLinearMap ∘ₗ c.repr.toLinearEquiv.toLinearMap
      else
        (EuclideanSpace.proj i.val).toLinearMap ∘ₗ b.repr.toLinearEquiv.toLinearMap
  have hker : LinearMap.ker constraints ≠ ⊥ := by
    intro h
    have hinj := LinearMap.ker_eq_bot.mp h
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card] at hdim
    have hcard : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
      rw [Fintype.card_subtype_compl (· = j)]
      simp
    rw [hcard] at hdim
    have hj := j.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  change constraints x = 0 at hx
  refine ⟨x, hx0, ?_, ?_⟩
  · intro i hi
    have hcoord := congrFun hx ⟨i, ne_of_gt hi⟩
    simpa [constraints, not_lt_of_ge hi.le] using hcoord
  · intro i hi
    have hcoord := congrFun hx ⟨i, ne_of_lt hi⟩
    simpa [constraints, hi] using hcoord

private lemma singularValue_le_add_norm_sub {d e : ℕ}
    (T S : RealVec d →ₗ[ℝ] RealVec e) (j : Fin d) :
    T.singularValues j ≤ S.singularValues j + ‖(T - S).toContinuousLinearMap‖ := by
  obtain ⟨x, hx, hT, hS⟩ := exists_common_vector (rightBasis T) (rightBasis S) j
  have hlower : T.singularValues j * ‖x‖ ≤ ‖T x‖ := by
    apply (sq_le_sq₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, norm_sq_in_basis (rightBasis T), Finset.mul_sum, norm_sq_in_rightBasis]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : j < i
    · simp [hT i hi]
    · exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (T.singularValues_nonneg _) (T.singularValues_nonneg _)).2
          (T.singularValues_antitone (show (i : ℕ) ≤ j from le_of_not_gt hi))) (sq_nonneg _)
  have hupper : ‖S x‖ ≤ S.singularValues j * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (S.singularValues_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, norm_sq_in_basis (rightBasis S), Finset.mul_sum, norm_sq_in_rightBasis]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i < j
    · simp [hS i hi]
    · exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (S.singularValues_nonneg _) (S.singularValues_nonneg _)).2
          (S.singularValues_antitone (show (j : ℕ) ≤ i from le_of_not_gt hi))) (sq_nonneg _)
  have hpert := (T - S).toContinuousLinearMap.le_opNorm x
  change ‖T x - S x‖ ≤ ‖(T - S).toContinuousLinearMap‖ * ‖x‖ at hpert
  apply le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx)
  calc
    T.singularValues j * ‖x‖ ≤ ‖T x‖ := hlower
    _ ≤ ‖T x - S x‖ + ‖S x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T x - S x) (S x)
    _ ≤ ‖(T - S).toContinuousLinearMap‖ * ‖x‖ + S.singularValues j * ‖x‖ :=
      add_le_add hpert hupper
    _ = _ := by rw [add_mul, add_comm]

theorem solution {m₁ m₂ n : ℕ} (_hn : 0 < n) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (idx : Fin n → Fin m₁ × Fin m₂) (y : Fin n → ℝ) (A₀ : RealMatrix m₁ m₂)
    (lam δ : ℝ) (_hlam : 0 < lam) (_hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : 2 * MatrixCompletion.spectralNorm (noiseMatrix idx y A₀) ≤ lam) :
    (∀ j : ℕ, j < min m₁ m₂ →
        |singularValue (bigX idx y) j - singularValue A₀ j| ≤
          MatrixCompletion.spectralNorm (bigX idx y - A₀)) ∧
      MatrixCompletion.spectralNorm (bigX idx y - A₀) =
        (m₁ : ℝ) * m₂ * MatrixCompletion.spectralNorm (noiseMatrix idx y A₀) ∧
      (m₁ : ℝ) * m₂ * MatrixCompletion.spectralNorm (noiseMatrix idx y A₀) ≤
        lam * ((m₁ : ℝ) * m₂) / 2 ∧
      lam * ((m₁ : ℝ) * m₂) / 2 = (1 - δ) * (lam / (1 - δ) * ((m₁ : ℝ) * m₂) / 2) := by
  let c : ℝ := (m₁ : ℝ) * m₂
  have hc : 0 < c := mul_pos (by exact_mod_cast hm₁) (by exact_mod_cast hm₂)
  have hscale : bigX idx y - A₀ = c • noiseMatrix idx y A₀ := by
    unfold bigX noiseMatrix
    change (c / n) • (∑ i, y i • designMatrix idx i) - A₀ =
      c • ((1 / (n : ℝ)) • (∑ i, y i • designMatrix idx i) - c⁻¹ • A₀)
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, mul_one_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    let index : Fin m₂ := ⟨j, hj.trans_le (min_le_right _ _)⟩
    let T := Matrix.toEuclideanLin (bigX idx y)
    let S := Matrix.toEuclideanLin A₀
    have hd : MatrixCompletion.spectralNorm (bigX idx y - A₀) = ‖(T - S).toContinuousLinearMap‖ := by
      simp only [MatrixCompletion.spectralNorm, map_sub, T, S]
    change |T.singularValues index - S.singularValues index| ≤ _
    rw [hd, abs_sub_le_iff]
    constructor
    · exact sub_le_iff_le_add'.mpr (singularValue_le_add_norm_sub T S index)
    · apply sub_le_iff_le_add'.mpr
      have h := singularValue_le_add_norm_sub S T index
      rwa [map_sub, norm_sub_rev, ← map_sub] at h
  · simp only [hscale, MatrixCompletion.spectralNorm, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, c]
  · change c * MatrixCompletion.spectralNorm (noiseMatrix idx y A₀) ≤ lam * c / 2
    have hb := mul_le_mul_of_nonneg_left hM hc.le
    linarith only [hb]
  · have hδ : 1 - δ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hδ1)
    field_simp
