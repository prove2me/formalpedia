-- Prove2me | solution 1 for LatentRobust.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T20:19:07.521425+00:00
-- url     : https://prove2.me/submissions/33c969b7-5171-4754-8456-8288aab10579

import Mathlib
import Definitions.hex_38.hex_4f.Def_LatentRobust_boundaryRisk
import Definitions.hex_d4.hex_3e.Def_LatentRobust_hStar
import Definitions.hex_e3.hex_17.Def_LatentRobust_hStarGLM
import Definitions.hex_35.hex_49.Def_LatentRobust_pinv
import Definitions.hex_53.hex_1a.Def_LatentRobust_sigmaMin
import Definitions.hex_15.hex_75.Def_LatentRobust_lpNorm
import Theorems.hex_fb.hex_60.Thm_LatentRobust_rho_ball_subset
import Definitions.hex_7e.hex_3f.Def_LatentRobust_latentFeature
import Definitions.hex_b7.hex_02.Def_LatentRobust_glmLaw
import Theorems.hex_43.hex_9c.Thm_LatentRobust_proposition_2_2

-- vendored from Solutions.Lib.LatentLinAlg
section Solutions_Lib_LatentLinAlg

/-! Linear algebra for the latent-model mission (arXiv:2110.11950, Javanmard-Mehrabi):
the Moore-Penrose inverse of `W Wᵀ` for a full-column-rank `W` in closed form, and the
smallest singular value as a Rayleigh-quotient bound. Own proofs (no port). -/

namespace P2mLib.Latent

open LatentRobust Matrix

section pinv

variable {m n : ℕ}

/-- The four Penrose equations determine `X` uniquely. -/
lemma isMoorePenrose_unique {A : Matrix (Fin m) (Fin n) ℝ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsMoorePenrose A X) (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hX
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hY
  have h1 : A * X = A * Y := by
    calc A * X = (A * Y * A) * X := by rw [hy1]
      _ = (A * Y) * (A * X) := by simp only [Matrix.mul_assoc]
      _ = (A * Y)ᵀ * (A * X)ᵀ := by rw [hy3, hx3]
      _ = (A * X * (A * Y))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (A * Y)ᵀ := by rw [← Matrix.mul_assoc, hx1]
      _ = A * Y := hy3
  have h2 : X * A = Y * A := by
    calc X * A = X * (A * Y * A) := by rw [hy1]
      _ = (X * A) * (Y * A) := by simp only [Matrix.mul_assoc]
      _ = (X * A)ᵀ * (Y * A)ᵀ := by rw [hy4, hx4]
      _ = (Y * A * (X * A))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (Y * A)ᵀ := by
        rw [show Y * A * (X * A) = Y * (A * X * A) by simp only [Matrix.mul_assoc], hx1]
      _ = Y * A := hy4
  calc X = X * A * X := hx2.symm
    _ = Y * A * X := by rw [h2]
    _ = Y * (A * X) := Matrix.mul_assoc _ _ _
    _ = Y * (A * Y) := by rw [h1]
    _ = Y * A * Y := (Matrix.mul_assoc _ _ _).symm
    _ = Y := hy2

lemma pinv_eq_of_isMoorePenrose {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin m) ℝ}
    (h : IsMoorePenrose A X) : pinv A = X :=
  isMoorePenrose_unique (Classical.epsilon_spec (p := IsMoorePenrose A) ⟨X, h⟩) h

end pinv

section rank

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

lemma eq_zero_of_rank_eq (hW : W.rank = k) {v : Fin k → ℝ} (hv : W.mulVec v = 0) : v = 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range W.mulVecLin) = k := hW
  simp only [Module.finrank_fin_fun, hr] at h
  have hk : Module.finrank ℝ (LinearMap.ker W.mulVecLin) = 0 := by omega
  have : LinearMap.ker W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
  have hmem : v ∈ LinearMap.ker W.mulVecLin := by simpa using hv
  rw [this] at hmem
  simpa using hmem

lemma dot_gram (v : Fin k → ℝ) : v ⬝ᵥ (Wᵀ * W) *ᵥ v = (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma isUnit_gram (hW : W.rank = k) : IsUnit (Wᵀ * W) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have key : ∀ w, (Wᵀ * W).mulVec w = 0 → w = 0 := by
    intro w hw
    have : W.mulVec w ⬝ᵥ W.mulVec w = 0 := by
      rw [← dot_gram, hw, dotProduct_zero]
    exact eq_zero_of_rank_eq W hW (dotProduct_self_eq_zero.mp this)
  have : (Wᵀ * W).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (key _ this)


/-- `Σ† = W (WᵀW)⁻² Wᵀ` for `Σ = W Wᵀ`, `W` of full column rank. -/
lemma pinv_gram (hW : W.rank = k) :
    pinv (W * Wᵀ) = W * (Wᵀ * W)⁻¹ * (Wᵀ * W)⁻¹ * Wᵀ := by
  have hU := isUnit_gram W hW
  have e1 : Wᵀ * W * (Wᵀ * W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have e2 : (Wᵀ * W)⁻¹ * (Wᵀ * W) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have e3 : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  set Ai := (Wᵀ * W)⁻¹
  have hSX : W * Wᵀ * (W * Ai * Ai * Wᵀ) = W * Ai * Wᵀ := by
    have : W * Wᵀ * (W * Ai * Ai * Wᵀ) = W * (Wᵀ * W * Ai) * Ai * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e1]; simp [Matrix.mul_assoc]
  have hXS : W * Ai * Ai * Wᵀ * (W * Wᵀ) = W * Ai * Wᵀ := by
    have : W * Ai * Ai * Wᵀ * (W * Wᵀ) = W * Ai * (Ai * (Wᵀ * W)) * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e2]; simp [Matrix.mul_assoc]
  have hP : (W * Ai * Wᵀ)ᵀ = W * Ai * Wᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, e3,
      Matrix.mul_assoc]
  apply pinv_eq_of_isMoorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSX]
    have : W * Ai * Wᵀ * (W * Wᵀ) = W * (Ai * (Wᵀ * W)) * Wᵀ := by simp only [Matrix.mul_assoc]
    rw [this, e2]; simp
  · rw [hXS]
    have : W * Ai * Wᵀ * (W * Ai * Ai * Wᵀ) = W * Ai * (Wᵀ * W * Ai) * Ai * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, e1]; simp [Matrix.mul_assoc]
  · rw [hSX]; exact hP
  · rw [hXS]; exact hP

end rank


section sigma

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

open scoped InnerProductSpace

lemma dot_self_eq {n : ℕ} (u : Fin n → ℝ) :
    u ⬝ᵥ u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma finrank_euclid : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp

/-- The eigenvalue of `TᵀT` behind `sigmaMin`. -/
private lemma sigmaMin_sq (hk : 1 ≤ k) :
    sigmaMin W ^ 2 = (Matrix.toEuclideanLin W).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclid ⟨k - 1, by omega⟩ := by
  unfold sigmaMin
  exact (Matrix.toEuclideanLin W).sq_singularValues_of_lt finrank_euclid (by omega)

/-- Rayleigh bound: `σ_min(W)² ‖v‖² ≤ ‖Wv‖²`. -/
lemma sigmaMin_sq_le (hk : 1 ≤ k) (v : Fin k → ℝ) :
    sigmaMin W ^ 2 * (v ⬝ᵥ v) ≤ (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
  set T := Matrix.toEuclideanLin W
  have hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis finrank_euclid
  set x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
  have hTx : T x = WithLp.toLp 2 (W *ᵥ v) := by simp [T, x]
  have h1 : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hTx]
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact dot_self_eq _
  have h2 : v ⬝ᵥ v = ⟪x, x⟫_ℝ := by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact dot_self_eq _
  have h3 : ∀ y : EuclideanSpace ℝ (Fin k), ∀ i,
      ⟪b i, (LinearMap.adjoint T ∘ₗ T) y⟫_ℝ = hT.eigenvalues finrank_euclid i * ⟪b i, y⟫_ℝ := by
    intro y i
    have := hT.eigenvectorBasis_apply_self_apply finrank_euclid y i
    simpa [OrthonormalBasis.repr_apply_apply] using this
  have h4 : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ =
      ∑ i, hT.eigenvalues finrank_euclid i * (⟪b i, x⟫_ℝ * ⟪b i, x⟫_ℝ) := by
    rw [← b.sum_inner_mul_inner x ((LinearMap.adjoint T ∘ₗ T) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3, real_inner_comm x (b i)]; ring
  have h5 : ⟪x, x⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (b i)]
  rw [h1, h2, h4, h5, sigmaMin_sq W hk, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle := hT.eigenvalues_antitone finrank_euclid
    (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from Nat.le_sub_one_of_lt i.2)
  nlinarith [mul_self_nonneg ⟪b i, x⟫_ℝ]

/-- The last eigenvector of `WᵀW` attains the bound. -/
lemma exists_sigmaMin_eigvec (hk : 1 ≤ k) :
    ∃ v : Fin k → ℝ, v ≠ 0 ∧ (Wᵀ * W) *ᵥ v = sigmaMin W ^ 2 • v := by
  set T := Matrix.toEuclideanLin W
  have hT := T.isSymmetric_adjoint_comp_self
  set i : Fin k := ⟨k - 1, by omega⟩
  have hev := hT.hasEigenvector_eigenvectorBasis finrank_euclid i
  refine ⟨(hT.eigenvectorBasis finrank_euclid i).ofLp, ?_, ?_⟩
  · intro h
    exact hev.2 (by ext j; simpa using congrFun h j)
  · have hmem := Module.End.mem_eigenspace_iff.mp hev.1
    rw [← sigmaMin_sq W hk] at hmem
    have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin Wᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have key : ∀ y : EuclideanSpace ℝ (Fin k),
        (Wᵀ * W) *ᵥ y.ofLp = ((LinearMap.adjoint T ∘ₗ T) y).ofLp := by
      intro y
      simp [hadj, T, Matrix.mulVec_mulVec]
    rw [key, hmem]
    simp

end sigma


section norms

variable {n : ℕ}

lemma dotProduct_self_nonneg' (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `lpNorm 2` is the Euclidean norm. -/
lemma lpNorm_two_eq (v : Fin n → ℝ) : lpNorm 2 v = Real.sqrt (v ⬝ᵥ v) := by
  unfold lpNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp [dotProduct, sq_abs, Real.rpow_two, sq]

lemma norm_toLp_eq_lpNorm (u : Fin n → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ = lpNorm 2 u := by
  rw [lpNorm_two_eq, dot_self_eq, Real.sqrt_sq (norm_nonneg _)]

lemma lpNorm_two_sq (v : Fin n → ℝ) : lpNorm 2 v ^ 2 = v ⬝ᵥ v := by
  rw [lpNorm_two_eq, Real.sq_sqrt (dotProduct_self_nonneg' v)]

lemma lpNorm_two_nonneg (v : Fin n → ℝ) : 0 ≤ lpNorm 2 v := by
  rw [lpNorm_two_eq]; exact Real.sqrt_nonneg _

lemma dotProduct_sq_le (u v : Fin n → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Cauchy-Schwarz for `lpNorm 2`. -/
lemma abs_dotProduct_le (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ lpNorm 2 u * lpNorm 2 v := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (lpNorm_two_nonneg u) (lpNorm_two_nonneg v))
  rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq]
  exact dotProduct_sq_le u v

end norms

section gramBound

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

lemma sigmaMin_pos (hk : 1 ≤ k) (hW : W.rank = k) : 0 < sigmaMin W := by
  obtain ⟨v, hv0, hv⟩ := exists_sigmaMin_eigvec W hk
  have hnn : 0 ≤ sigmaMin W := LinearMap.singularValues_nonneg _ _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul] at hv
    have : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = 0 := by rw [← dot_gram, hv, dotProduct_zero]
    exact hv0 (eq_zero_of_rank_eq W hW (dotProduct_self_eq_zero.mp this))

/-- If `WᵀW v = m` then `σ_min² ‖Wv‖² ≤ ‖m‖²`. -/
lemma sigmaMin_sq_mul_le (hk : 1 ≤ k) (v m : Fin k → ℝ) (h : (Wᵀ * W) *ᵥ v = m) :
    sigmaMin W ^ 2 * ((W *ᵥ v) ⬝ᵥ (W *ᵥ v)) ≤ m ⬝ᵥ m := by
  set a := (W *ᵥ v) ⬝ᵥ (W *ᵥ v) with ha
  have h1 : a = v ⬝ᵥ m := by rw [ha, ← dot_gram, h]
  have h2 := sigmaMin_sq_le W hk v
  have h3 : a ^ 2 ≤ (v ⬝ᵥ v) * (m ⬝ᵥ m) := by rw [h1]; exact dotProduct_sq_le v m
  have ha0 : 0 ≤ a := dotProduct_self_nonneg' _
  have hs : 0 ≤ sigmaMin W ^ 2 := sq_nonneg _
  have hm : 0 ≤ m ⬝ᵥ m := dotProduct_self_nonneg' _
  rcases ha0.lt_or_eq with hpos | hz
  · have h4 : a * (sigmaMin W ^ 2 * a) ≤ a * (m ⬝ᵥ m) :=
      calc a * (sigmaMin W ^ 2 * a) = sigmaMin W ^ 2 * a ^ 2 := by ring
        _ ≤ sigmaMin W ^ 2 * ((v ⬝ᵥ v) * (m ⬝ᵥ m)) := mul_le_mul_of_nonneg_left h3 hs
        _ = (sigmaMin W ^ 2 * (v ⬝ᵥ v)) * (m ⬝ᵥ m) := by ring
        _ ≤ a * (m ⬝ᵥ m) := mul_le_mul_of_nonneg_right h2 hm
    exact le_of_mul_le_mul_left h4 hpos
  · rw [← hz]; simpa using hm

end gramBound


section pinvForms

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

private lemma gram_inv_mul (hW : W.rank = k) : Wᵀ * W * (Wᵀ * W)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW))

private lemma gram_inv_transpose : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma dot_mulVec_transpose (z : Fin k → ℝ) (y : Fin d → ℝ) :
    (W *ᵥ z) ⬝ᵥ y = z ⬝ᵥ (Wᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma gram_mulVec_inv (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W) *ᵥ ((Wᵀ * W)⁻¹ *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, gram_inv_mul W hW, Matrix.one_mulVec]

lemma inv_gram_mulVec (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W)⁻¹ *ᵥ ((Wᵀ * W) *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW)), Matrix.one_mulVec]

lemma inv_gram_mulVec' (hW : W.rank = k) (m : Fin k → ℝ) :
    (Wᵀ * W)⁻¹ *ᵥ ((Wᵀ * W) *ᵥ m) = m := inv_gram_mulVec W hW m

/-- `Σ† = Bᵀ B` with `B = (WᵀW)⁻¹ Wᵀ`. -/
lemma pinv_eq_gram (hW : W.rank = k) :
    pinv (W * Wᵀ) = ((Wᵀ * W)⁻¹ * Wᵀ)ᵀ * ((Wᵀ * W)⁻¹ * Wᵀ) := by
  rw [pinv_gram W hW, Matrix.transpose_mul, Matrix.transpose_transpose, gram_inv_transpose]
  simp only [Matrix.mul_assoc]

lemma pinv_mulVec_W (hW : W.rank = k) (μ : Fin k → ℝ) :
    pinv (W * Wᵀ) *ᵥ (W *ᵥ μ) = W *ᵥ ((Wᵀ * W)⁻¹ *ᵥ μ) := by
  rw [pinv_gram W hW]
  simp only [Matrix.mulVec_mulVec]
  have : Wᵀ * W = Wᵀ * W := rfl
  have h : W * (Wᵀ * W)⁻¹ * (Wᵀ * W)⁻¹ * Wᵀ * W = W * (Wᵀ * W)⁻¹ := by
    calc _ = W * (Wᵀ * W)⁻¹ * ((Wᵀ * W)⁻¹ * (Wᵀ * W)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram W hW)),
          Matrix.mul_one]
  rw [h]

/-- `(Wz)ᵀ Σ† (Wμ) = zᵀ μ`. -/
lemma dot_W_pinv (hW : W.rank = k) (z μ : Fin k → ℝ) :
    (W *ᵥ z) ⬝ᵥ (pinv (W * Wᵀ) *ᵥ (W *ᵥ μ)) = z ⬝ᵥ μ := by
  rw [pinv_mulVec_W W hW, dot_mulVec_transpose]
  have := gram_mulVec_inv W hW μ
  rw [← Matrix.mulVec_mulVec] at this
  rw [this]

end pinvForms


section sqrtPinv

variable {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)

private lemma sq_le_lpNorm {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

/-- `‖Σ† Wμ‖ ≤ ‖μ‖/σ_min(W)`. -/
lemma lpNorm_pinv_W_le (hk : 1 ≤ k) (hW : W.rank = k) (μ : Fin k → ℝ) :
    lpNorm 2 (pinv (W * Wᵀ) *ᵥ (W *ᵥ μ)) ≤ lpNorm 2 μ / sigmaMin W := by
  have hσ := sigmaMin_pos W hk hW
  rw [pinv_mulVec_W W hW, le_div_iff₀ hσ]
  have h := sigmaMin_sq_mul_le W hk ((Wᵀ * W)⁻¹ *ᵥ μ) μ (gram_mulVec_inv W hW μ)
  rw [← lpNorm_two_sq, ← lpNorm_two_sq] at h
  exact sq_le_lpNorm (lpNorm_two_nonneg _) (by nlinarith)

lemma pinv_posSemidef (hW : W.rank = k) : (pinv (W * Wᵀ)).PosSemidef := by
  rw [pinv_eq_gram W hW]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self ((Wᵀ * W)⁻¹ * Wᵀ)

section cfc
open scoped MatrixOrder

lemma cfc_sqrt_mul_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
    cfc Real.sqrt S * cfc Real.sqrt S = S := by
  have h0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  rw [← cfc_mul Real.sqrt Real.sqrt S]
  calc cfc (fun x => Real.sqrt x * Real.sqrt x) S = cfc (fun x : ℝ => x) S := by
        apply cfc_congr
        intro x hx
        exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx)
    _ = S := cfc_id' ℝ S

lemma cfc_sqrt_transpose {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (cfc Real.sqrt S)ᵀ = cfc Real.sqrt S := by
  have : IsSelfAdjoint (cfc Real.sqrt S) := cfc_predicate _ _
  exact this

end cfc

/-- `‖Σ†^{1/2} x‖² = xᵀ Σ† x`. -/
lemma sqrt_pinv_dot (hW : W.rank = k) (x : Fin d → ℝ) :
    (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) ⬝ᵥ (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) =
      x ⬝ᵥ (pinv (W * Wᵀ) *ᵥ x) := by
  set S := pinv (W * Wᵀ)
  have h1 := cfc_sqrt_mul_self S (pinv_posSemidef W hW)
  have h2 := cfc_sqrt_transpose S
  have := dot_gram (cfc Real.sqrt S) x
  rw [h2, h1] at this
  exact this.symm

/-- `‖Σ†^{1/2} Wμ‖ = ‖μ‖`. -/
lemma lpNorm_sqrt_pinv_W (hW : W.rank = k) (μ : Fin k → ℝ) :
    lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ (W *ᵥ μ)) = lpNorm 2 μ := by
  rw [lpNorm_two_eq, lpNorm_two_eq, sqrt_pinv_dot W hW, dot_W_pinv W hW]

/-- `xᵀ Σ† x = ‖(WᵀW)⁻¹ Wᵀ x‖²`. -/
lemma pinv_quad (hW : W.rank = k) (x : Fin d → ℝ) :
    x ⬝ᵥ (pinv (W * Wᵀ) *ᵥ x) =
      ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x)) ⬝ᵥ ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x)) := by
  rw [pinv_eq_gram W hW, dot_gram, ← Matrix.mulVec_mulVec]

/-- Upper bound for `‖Σ†^{1/2} x‖`. -/
lemma lpNorm_sqrt_pinv_le (hk : 1 ≤ k) (hW : W.rank = k) (x : Fin d → ℝ) :
    lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) ≤ lpNorm 2 x / sigmaMin W := by
  have hσ := sigmaMin_pos W hk hW
  rw [le_div_iff₀ hσ]
  set v := (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x) with hv
  have hAv : (Wᵀ * W) *ᵥ v = Wᵀ *ᵥ x := gram_mulVec_inv W hW _
  set b := (W *ᵥ v) ⬝ᵥ (W *ᵥ v) with hb
  have hb1 : b = (W *ᵥ v) ⬝ᵥ x := by
    rw [hb, ← dot_gram, hAv, dot_mulVec_transpose W v x]
  have hb0 : 0 ≤ b := dotProduct_self_nonneg' _
  have hbx : b ≤ x ⬝ᵥ x := by
    rcases hb0.lt_or_eq with hpos | hz
    · have h1 : b * b ≤ b * (x ⬝ᵥ x) := by
        calc b * b = ((W *ᵥ v) ⬝ᵥ x) ^ 2 := by rw [← hb1]; ring
          _ ≤ b * (x ⬝ᵥ x) := dotProduct_sq_le _ _
      exact le_of_mul_le_mul_left h1 hpos
    · rw [← hz]; exact dotProduct_self_nonneg' _
  have hσv := sigmaMin_sq_le W hk v
  apply sq_le_lpNorm (lpNorm_two_nonneg _)
  rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq, sqrt_pinv_dot W hW, pinv_quad W hW, ← hv]
  nlinarith

/-- The bound is attained at `x = W v₀`, `v₀` the bottom eigenvector of `WᵀW`. -/
lemma exists_lpNorm_sqrt_pinv_eq (hk : 1 ≤ k) (hW : W.rank = k) :
    ∃ x : Fin d → ℝ, x ≠ 0 ∧
      lpNorm 2 (cfc Real.sqrt (pinv (W * Wᵀ)) *ᵥ x) * sigmaMin W = lpNorm 2 x := by
  have hσ := sigmaMin_pos W hk hW
  obtain ⟨v₀, hv0, hv⟩ := exists_sigmaMin_eigvec W hk
  have hpos : 0 < v₀ ⬝ᵥ v₀ := by
    rcases (dotProduct_self_nonneg' v₀).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv0
  have hxx : (W *ᵥ v₀) ⬝ᵥ (W *ᵥ v₀) = sigmaMin W ^ 2 * (v₀ ⬝ᵥ v₀) := by
    rw [← dot_gram, hv, dotProduct_smul, smul_eq_mul]
  refine ⟨W *ᵥ v₀, ?_, ?_⟩
  · intro h
    rw [h, dotProduct_zero] at hxx
    have : 0 < sigmaMin W ^ 2 * (v₀ ⬝ᵥ v₀) := mul_pos (pow_pos hσ 2) hpos
    linarith
  · apply (sq_eq_sq₀ (mul_nonneg (lpNorm_two_nonneg _) hσ.le) (lpNorm_two_nonneg _)).mp
    rw [mul_pow, lpNorm_two_sq, lpNorm_two_sq, sqrt_pinv_dot W hW, pinv_quad W hW, hxx]
    have e : (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ (W *ᵥ v₀)) = v₀ := by
      have := inv_gram_mulVec W hW v₀
      rw [← Matrix.mulVec_mulVec] at this
      exact this
    rw [e]; ring

end sqrtPinv

end P2mLib.Latent

end Solutions_Lib_LatentLinAlg

-- vendored from Solutions.Lib.LatentMeasure
section Solutions_Lib_LatentMeasure

/-! Measure-theoretic part of the latent-model mission (arXiv:2110.11950): the generator
`φ`, the mixture law and the Gaussian slab bound. Own proofs (no port). -/

namespace P2mLib.Latent

open LatentRobust MeasureTheory ProbabilityTheory Matrix Filter Set

section phi

variable {φ : ℝ → ℝ} {c : ℝ}

lemma strictMono_of_deriv_ge (hc : 0 < c) (hd : ∀ t, c ≤ deriv φ t) : StrictMono φ :=
  strictMono_of_deriv_pos fun t => lt_of_lt_of_le hc (hd t)

lemma surjective_of_deriv_ge (hc : 0 < c) (hφ : Differentiable ℝ φ) (hd : ∀ t, c ≤ deriv φ t) :
    Function.Surjective φ := by
  have key : ∀ x y, x ≤ y → c * (y - x) ≤ φ y - φ x := fun x y hxy =>
    convex_univ.mul_sub_le_image_sub_of_le_deriv hφ.continuous.continuousOn
      hφ.differentiableOn (by simpa using fun x => hd x) x (mem_univ _) y (mem_univ _) hxy
  apply hφ.continuous.surjective
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (φ 0)
      ((tendsto_id.const_mul_atTop hc)))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := key 0 t ht
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (φ 0)
      ((tendsto_const_mul_atBot_of_pos hc).2 tendsto_id))
    filter_upwards [eventually_le_atBot 0] with t ht
    have := key t 0 ht
    simp only [id]; linarith

lemma invFun_apply_phi (hc : 0 < c) (hd : ∀ t, c ≤ deriv φ t) (t : ℝ) :
    Function.invFun φ (φ t) = t :=
  Function.leftInverse_invFun (strictMono_of_deriv_ge hc hd).injective t

lemma phi_invFun_apply (hc : 0 < c) (hφ : Differentiable ℝ φ) (hd : ∀ t, c ≤ deriv φ t) (y : ℝ) :
    φ (Function.invFun φ y) = y :=
  Function.invFun_eq (surjective_of_deriv_ge hc hφ hd y)

lemma measurable_invFun_phi (hc : 0 < c) (hφ : Differentiable ℝ φ) (hd : ∀ t, c ≤ deriv φ t) :
    Measurable (Function.invFun φ) := by
  apply Monotone.measurable
  intro x y hxy
  have h := strictMono_of_deriv_ge hc hd
  rw [← h.le_iff_le, phi_invFun_apply hc hφ hd, phi_invFun_apply hc hφ hd]
  exact hxy

end phi


section gmm

variable {d k : ℕ} {φ : ℝ → ℝ} {c : ℝ}

/-- `φ⁻¹(G(z)) = W z`: the manifold coordinates are recovered by the entrywise inverse. -/
lemma rho_latentFeature (hc : 0 < c) (hd : ∀ t, c ≤ deriv φ t)
    (W : Matrix (Fin d) (Fin k) ℝ) (z : Fin k → ℝ) :
    (fun i => Function.invFun φ (latentFeature W φ z i)) = W *ᵥ z := by
  funext i; simp [latentFeature, invFun_apply_phi hc hd]

lemma measurable_latentFeature (W : Matrix (Fin d) (Fin k) ℝ) (hφ : Measurable φ) :
    Measurable (latentFeature W φ) := by
  refine measurable_pi_iff.mpr fun i => hφ.comp ?_
  exact (continuous_apply i |>.comp (Continuous.matrix_mulVec continuous_const continuous_id)).measurable

/-- The pushforward map of the `y = +1` component. -/
noncomputable def fPlus (M : LatentGMM d k) (g : Fin k → ℝ) : (Fin d → ℝ) × ℝ :=
  (latentFeature M.W M.φ (M.μ + g), 1)

/-- The pushforward map of the `y = -1` component. -/
noncomputable def fMinus (M : LatentGMM d k) (g : Fin k → ℝ) : (Fin d → ℝ) × ℝ :=
  (latentFeature M.W M.φ (-M.μ + g), -1)

lemma measurable_fPlus (M : LatentGMM d k) (hφ : Measurable M.φ) : Measurable (fPlus M) :=
  ((measurable_latentFeature M.W hφ).comp (measurable_const_add _)).prodMk measurable_const

lemma measurable_fMinus (M : LatentGMM d k) (hφ : Measurable M.φ) : Measurable (fMinus M) :=
  ((measurable_latentFeature M.W hφ).comp (measurable_const_add _)).prodMk measurable_const

lemma gmmLaw_apply (M : LatentGMM d k) (hφ : Measurable M.φ) {T : Set ((Fin d → ℝ) × ℝ)}
    (hT : MeasurableSet T) :
    gmmLaw M T = ENNReal.ofReal M.π * stdNormal k (fPlus M ⁻¹' T) +
      ENNReal.ofReal (1 - M.π) * stdNormal k (fMinus M ⁻¹' T) := by
  simp only [gmmLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal M.π * (stdNormal k).map (fPlus M) T +
    ENNReal.ofReal (1 - M.π) * (stdNormal k).map (fMinus M) T = _
  rw [Measure.map_apply (measurable_fPlus M hφ) hT, Measure.map_apply (measurable_fMinus M hφ) hT]

instance isProbabilityMeasure_stdNormal : IsProbabilityMeasure (stdNormal k) := by
  unfold stdNormal; infer_instance

lemma isProbabilityMeasure_gmmLaw (M : LatentGMM d k) (hφ : Measurable M.φ) (h0 : 0 ≤ M.π)
    (h1 : M.π ≤ 1) : IsProbabilityMeasure (gmmLaw M) := by
  constructor
  rw [gmmLaw_apply M hφ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]
  simp

end gmm


section gaussianSlab

variable {k : ℕ}

/-- `g ↦ g·μ` maps the standard Gaussian to `N(0, ‖μ‖²)`. -/
lemma stdNormal_map_dot (μ : Fin k → ℝ) :
    (stdNormal k).map (fun g => g ⬝ᵥ μ) = gaussianReal 0 (lpNorm 2 μ ^ 2).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 μ) with hL
  have h1 : (fun g : Fin k → ℝ => g ⬝ᵥ μ) = L ∘ (WithLp.toLp 2) := by
    funext g
    simp [hL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : (stdNormal k).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
    map_pi_eq_stdGaussian
  have h3 := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin k))) L
  rw [h1, ← Measure.map_map L.continuous.measurable (by fun_prop)]
  change ((stdNormal k).map (WithLp.toLp 2)).map L = _
  rw [h2, h3, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 2
  rw [hL, innerSL_apply_norm, norm_toLp_eq_lpNorm]

/-- A slab of width `δ` orthogonal to `μ ≠ 0` has Gaussian mass at most `δ/(√(2π)‖μ‖)`. -/
lemma stdNormal_slab_le (μ : Fin k → ℝ) (hμ : μ ≠ 0) (a δ : ℝ) (hδ : 0 ≤ δ) :
    stdNormal k {g | a ≤ g ⬝ᵥ μ ∧ g ⬝ᵥ μ ≤ a + δ} ≤
      ENNReal.ofReal (δ / (Real.sqrt (2 * Real.pi) * lpNorm 2 μ)) := by
  have hpos : 0 < lpNorm 2 μ := by
    rw [lpNorm_two_eq]
    apply Real.sqrt_pos.mpr
    rcases (dotProduct_self_nonneg' μ).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hμ
  set v : NNReal := (lpNorm 2 μ ^ 2).toNNReal with hv
  have hvR : (v : ℝ) = lpNorm 2 μ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hvR; simp at hvR; exact absurd hvR.symm (by positivity)
  have hdot : Measurable fun g : Fin k → ℝ => g ⬝ᵥ μ := by
    unfold dotProduct; fun_prop
  have hset : {g : Fin k → ℝ | a ≤ g ⬝ᵥ μ ∧ g ⬝ᵥ μ ≤ a + δ} =
      (fun g : Fin k → ℝ => g ⬝ᵥ μ) ⁻¹' Set.Icc a (a + δ) := rfl
  rw [hset, ← Measure.map_apply hdot measurableSet_Icc, stdNormal_map_dot, ← hv,
    gaussianReal_apply 0 hv0]
  have hB : ∀ x, gaussianPDF 0 v x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
    intro x
    rw [gaussianPDF_def]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    have : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
      rw [neg_div]; linarith
    have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
    nlinarith
  calc ∫⁻ x in Set.Icc a (a + δ), gaussianPDF 0 v x
      ≤ ∫⁻ _ in Set.Icc a (a + δ), ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) :=
        setLIntegral_mono' measurableSet_Icc fun x _ => hB x
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) * ENNReal.ofReal δ := by
        rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
    _ = ENNReal.ofReal (δ / (Real.sqrt (2 * Real.pi) * lpNorm 2 μ)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hvR, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hpos.le]
        congr 1; field_simp

end gaussianSlab

end P2mLib.Latent

end Solutions_Lib_LatentMeasure

-- vendored from Solutions.Lib.LatentBR
section Solutions_Lib_LatentBR

/-! Boundary-risk bounds for the latent Gaussian mixture (arXiv:2110.11950, App. A.3):
the closed-form slab bound and its Gaussian evaluation. Own proofs (no port). -/

namespace P2mLib.Latent

open LatentRobust MeasureTheory ProbabilityTheory Matrix

section sgn

lemma sgn_eq_one_iff {t : ℝ} : sgn t = 1 ↔ 0 < t := by
  unfold sgn; by_cases h : 0 < t <;> norm_num [h]

lemma sgn_eq_neg_one_iff {t : ℝ} : sgn t = -1 ↔ t ≤ 0 := by
  unfold sgn
  by_cases h : 0 < t
  · simp only [h, if_true]; constructor <;> intro h' <;> [norm_num at h'; linarith]
  · simp only [h, if_false]; simpa using h

lemma sgn_cases (t : ℝ) : sgn t = 1 ∨ sgn t = -1 := by
  unfold sgn; split_ifs <;> simp

end sgn

section closedForm

variable {d k : ℕ}

/-- The adversary moves `φ⁻¹(x)ᵀ Σ†μ̃` by at most `(ε/c)‖Σ†μ̃‖`. -/
lemma abs_score_sub_le {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hφ : Differentiable ℝ φ)
    (hd : ∀ t, c ≤ deriv φ t) (a : Fin d → ℝ) (x x' : Fin d → ℝ) (ε : ℝ)
    (hx : lpNorm 2 (x' - x) ≤ ε) :
    |(fun i => Function.invFun φ (x' i)) ⬝ᵥ a - (fun i => Function.invFun φ (x i)) ⬝ᵥ a| ≤
      ε / c * lpNorm 2 a := by
  have hball := rho_ball_subset φ c hc hφ hd x ε ⟨x', hx, rfl⟩
  rw [← sub_dotProduct]
  exact (abs_dotProduct_le _ _).trans
    (mul_le_mul_of_nonneg_right hball (lpNorm_two_nonneg _))


/-- **Closed-form step.** -/
lemma closed_form {d k : ℕ} (M : LatentGMM d k) (c : ℝ) (hc : 0 < c)
    (hM : IsStandardGenerator M.W M.φ c) (hπ0 : 0 < M.π) (hπ1 : M.π < 1)
    (ε : ℝ) (_hε : 0 ≤ ε) :
    let S := pinv (M.W * M.W.transpose)
    let μt := M.W.mulVec M.μ
    let q := logOdds M
    let ρ := fun x : Fin d → ℝ => fun i => Function.invFun M.φ (x i)
    let δ := ε / c * lpNorm 2 (S.mulVec μt)
    boundaryRisk 2 ε (gmmLaw M) (hStar M) ≤
      (gmmLaw M {xy | q / 2 ≤ ρ xy.1 ⬝ᵥ S.mulVec μt ∧ ρ xy.1 ⬝ᵥ S.mulVec μt ≤ q / 2 + δ ∧
          xy.2 = 1}).toReal +
        (gmmLaw M {xy | q / 2 - δ ≤ ρ xy.1 ⬝ᵥ S.mulVec μt ∧ ρ xy.1 ⬝ᵥ S.mulVec μt ≤ q / 2 ∧
          xy.2 = -1}).toReal := by
  intro S μt q ρ δ
  obtain ⟨_hk, _hrank, hdiff, hd⟩ := hM
  have hφm : Measurable M.φ := hdiff.continuous.measurable
  have := isProbabilityMeasure_gmmLaw M hφm hπ0.le hπ1.le
  set a := S.mulVec μt with ha
  have hρm : Measurable ρ := measurable_pi_iff.mpr fun i =>
    (measurable_invFun_phi hc hdiff hd).comp (measurable_pi_apply i)
  have hsm : Measurable fun x : Fin d → ℝ => ρ x ⬝ᵥ a := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hρm).mul measurable_const
  have hsg : ∀ x, hStar M x = sgn (ρ x ⬝ᵥ a - q / 2) := fun x => rfl
  set Tp : Set ((Fin d → ℝ) × ℝ) :=
    {xy | q / 2 ≤ ρ xy.1 ⬝ᵥ a ∧ ρ xy.1 ⬝ᵥ a ≤ q / 2 + δ ∧ xy.2 = 1} with hTp
  set Tm : Set ((Fin d → ℝ) × ℝ) :=
    {xy | q / 2 - δ ≤ ρ xy.1 ⬝ᵥ a ∧ ρ xy.1 ⬝ᵥ a ≤ q / 2 ∧ xy.2 = -1} with hTm
  set N : Set ((Fin d → ℝ) × ℝ) := {xy | xy.2 ≠ 1 ∧ xy.2 ≠ -1} with hN
  have hNm : MeasurableSet N :=
    (measurable_snd (measurableSet_singleton (1 : ℝ)).compl).inter
      (measurable_snd (measurableSet_singleton (-1 : ℝ)).compl)
  have hN0 : gmmLaw M N = 0 := by
    rw [gmmLaw_apply M hφm hNm]
    simp [fPlus, fMinus, hN]
  set ES : Set ((Fin d → ℝ) × ℝ) := {xy | hStar M xy.1 * xy.2 ≤ 0} with hES
  set EA : Set ((Fin d → ℝ) × ℝ) :=
    {xy | ∃ x' : Fin d → ℝ, lpNorm 2 (x' - xy.1) ≤ ε ∧ hStar M x' * xy.2 ≤ 0} with hEA
  have hsub : EA ⊆ ES ∪ Tp ∪ Tm ∪ N := by
    rintro ⟨x, y⟩ ⟨x', hx', hh'⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, hES, hTp, hTm, hN] at hh' ⊢
    by_cases hS : hStar M x * y ≤ 0
    · exact Or.inl (Or.inl (Or.inl hS))
    by_cases hy1 : y = 1
    · subst hy1
      have hb := abs_score_sub_le hc hdiff hd a x x' ε hx'
      rw [abs_le] at hb
      rw [hsg] at hS hh'
      rcases sgn_cases (ρ x ⬝ᵥ a - q / 2) with h1 | h1
      · rcases sgn_cases (ρ x' ⬝ᵥ a - q / 2) with h2 | h2
        · rw [h2] at hh'; norm_num at hh'
        · have h1' := sgn_eq_one_iff.mp h1
          have h2' := sgn_eq_neg_one_iff.mp h2
          refine Or.inl (Or.inl (Or.inr ⟨by linarith, ?_, rfl⟩))
          linarith [hb.1, hb.2]
      · rw [h1] at hS; norm_num at hS
    by_cases hy2 : y = -1
    · subst hy2
      have hb := abs_score_sub_le hc hdiff hd a x x' ε hx'
      rw [abs_le] at hb
      rw [hsg] at hS hh'
      rcases sgn_cases (ρ x ⬝ᵥ a - q / 2) with h1 | h1
      · rw [h1] at hS; norm_num at hS
      · rcases sgn_cases (ρ x' ⬝ᵥ a - q / 2) with h2 | h2
        · have h1' := sgn_eq_neg_one_iff.mp h1
          have h2' := sgn_eq_one_iff.mp h2
          refine Or.inl (Or.inr ⟨?_, by linarith, rfl⟩)
          linarith [hb.1, hb.2]
        · rw [h2] at hh'; norm_num at hh'
    · exact Or.inr ⟨hy1, hy2⟩
  have hmeas : gmmLaw M EA ≤ gmmLaw M ES + gmmLaw M Tp + gmmLaw M Tm := by
    calc gmmLaw M EA ≤ gmmLaw M (ES ∪ Tp ∪ Tm ∪ N) := measure_mono hsub
      _ ≤ gmmLaw M (ES ∪ Tp ∪ Tm) + gmmLaw M N := measure_union_le _ _
      _ = gmmLaw M (ES ∪ Tp ∪ Tm) := by rw [hN0, add_zero]
      _ ≤ gmmLaw M (ES ∪ Tp) + gmmLaw M Tm := measure_union_le _ _
      _ ≤ gmmLaw M ES + gmmLaw M Tp + gmmLaw M Tm := by
          gcongr; exact measure_union_le _ _
  have h1 := ENNReal.toReal_mono (by finiteness) hmeas
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
  unfold boundaryRisk adversarialRisk standardRisk
  linarith


/-- The Gaussian evaluation of the closed-form bound: for `μ ≠ 0`,
`BR(h*) ≤ (ε/c) ‖Σ†Wμ‖ / (√(2π) ‖μ‖)`. -/
lemma br_le_gauss {d k : ℕ} (M : LatentGMM d k) (c : ℝ) (hc : 0 < c)
    (hM : IsStandardGenerator M.W M.φ c) (hπ0 : 0 < M.π) (hπ1 : M.π < 1) (hμ : M.μ ≠ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    boundaryRisk 2 ε (gmmLaw M) (hStar M) ≤
      ε / c * lpNorm 2 (pinv (M.W * M.W.transpose) *ᵥ (M.W *ᵥ M.μ)) /
        (Real.sqrt (2 * Real.pi) * lpNorm 2 M.μ) := by
  have hcf := closed_form M c hc hM hπ0 hπ1 ε hε
  obtain ⟨_hk, hrank, hdiff, hd⟩ := hM
  have hφm : Measurable M.φ := hdiff.continuous.measurable
  simp only at hcf
  set a := pinv (M.W * M.W.transpose) *ᵥ (M.W *ᵥ M.μ) with ha
  set q := logOdds M
  set δ := ε / c * lpNorm 2 a with hδ
  set K := δ / (Real.sqrt (2 * Real.pi) * lpNorm 2 M.μ) with hK
  have hδ0 : 0 ≤ δ := mul_nonneg (div_nonneg hε hc.le) (lpNorm_two_nonneg _)
  have hK0 : 0 ≤ K := by
    apply div_nonneg hδ0; exact mul_nonneg (Real.sqrt_nonneg _) (lpNorm_two_nonneg _)
  have hρm : Measurable fun x : Fin d → ℝ => fun i => Function.invFun M.φ (x i) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_invFun_phi hc hdiff hd).comp (measurable_pi_apply i)
  have hsm : Measurable fun x : Fin d → ℝ => (fun i => Function.invFun M.φ (x i)) ⬝ᵥ a := by
    unfold dotProduct
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hρm).mul measurable_const
  have hsc : ∀ z : Fin k → ℝ,
      (fun i => Function.invFun M.φ (latentFeature M.W M.φ z i)) ⬝ᵥ a = z ⬝ᵥ M.μ := by
    intro z
    rw [rho_latentFeature hc hd, ha, dot_W_pinv M.W hrank]
  have hTpm : MeasurableSet {xy : (Fin d → ℝ) × ℝ | q / 2 ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 + δ ∧ xy.2 = 1} := by
    refine (measurableSet_le measurable_const (hsm.comp measurable_fst)).inter
      ((measurableSet_le (hsm.comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const))
  have hTmm : MeasurableSet {xy : (Fin d → ℝ) × ℝ | q / 2 - δ ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 ∧ xy.2 = -1} := by
    refine (measurableSet_le measurable_const (hsm.comp measurable_fst)).inter
      ((measurableSet_le (hsm.comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const))
  have hP : IsProbabilityMeasure (gmmLaw M) :=
    isProbabilityMeasure_gmmLaw M hφm hπ0.le hπ1.le
  have h1 : (gmmLaw M {xy : (Fin d → ℝ) × ℝ | q / 2 ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 + δ ∧ xy.2 = 1}).toReal ≤ M.π * K := by
    rw [gmmLaw_apply M hφm hTpm]
    have hem : fMinus M ⁻¹' {xy : (Fin d → ℝ) × ℝ | q / 2 ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 + δ ∧ xy.2 = 1} = ∅ := by
      ext g; simp [fMinus]; intro _ _; norm_num
    rw [hem, measure_empty, mul_zero, add_zero]
    have hsl := stdNormal_slab_le M.μ hμ (q / 2 - M.μ ⬝ᵥ M.μ) δ hδ0
    have hsub : fPlus M ⁻¹' {xy : (Fin d → ℝ) × ℝ | q / 2 ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 + δ ∧ xy.2 = 1} ⊆
        {g | q / 2 - M.μ ⬝ᵥ M.μ ≤ g ⬝ᵥ M.μ ∧ g ⬝ᵥ M.μ ≤ q / 2 - M.μ ⬝ᵥ M.μ + δ} := by
      intro g hg
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, fPlus, hsc, add_dotProduct] at hg
      constructor <;> linarith [hg.1, hg.2.1]
    calc (ENNReal.ofReal M.π * stdNormal k _).toReal
        ≤ (ENNReal.ofReal M.π * ENNReal.ofReal K).toReal := by
          apply ENNReal.toReal_mono (by finiteness)
          exact mul_le_mul' le_rfl ((measure_mono hsub).trans hsl)
      _ = M.π * K := by rw [← ENNReal.ofReal_mul hπ0.le, ENNReal.toReal_ofReal (by positivity)]
  have h2 : (gmmLaw M {xy : (Fin d → ℝ) × ℝ | q / 2 - δ ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 ∧ xy.2 = -1}).toReal ≤ (1 - M.π) * K := by
    rw [gmmLaw_apply M hφm hTmm]
    have hem : fPlus M ⁻¹' {xy : (Fin d → ℝ) × ℝ | q / 2 - δ ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 ∧ xy.2 = -1} = ∅ := by
      ext g; simp [fPlus]; intro _ _; norm_num
    rw [hem, measure_empty, mul_zero, zero_add]
    have hsl := stdNormal_slab_le M.μ hμ (q / 2 - δ + M.μ ⬝ᵥ M.μ) δ hδ0
    have hsub : fMinus M ⁻¹' {xy : (Fin d → ℝ) × ℝ | q / 2 - δ ≤ (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ∧
      (fun i => Function.invFun M.φ (xy.1 i)) ⬝ᵥ a ≤ q / 2 ∧ xy.2 = -1} ⊆
        {g | q / 2 - δ + M.μ ⬝ᵥ M.μ ≤ g ⬝ᵥ M.μ ∧ g ⬝ᵥ M.μ ≤ q / 2 - δ + M.μ ⬝ᵥ M.μ + δ} := by
      intro g hg
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, fMinus, hsc, add_dotProduct, neg_dotProduct] at hg
      constructor <;> linarith [hg.1, hg.2.1]
    calc (ENNReal.ofReal (1 - M.π) * stdNormal k _).toReal
        ≤ (ENNReal.ofReal (1 - M.π) * ENNReal.ofReal K).toReal := by
          apply ENNReal.toReal_mono (by finiteness)
          exact mul_le_mul' le_rfl ((measure_mono hsub).trans hsl)
      _ = (1 - M.π) * K := by
          rw [← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
  calc _ ≤ _ := hcf
    _ ≤ M.π * K + (1 - M.π) * K := add_le_add h1 h2
    _ = K := by ring


/-- For `μ = 0` the classifier is constant, so the adversary gains nothing. -/
lemma br_le_zero_of_mu_zero {d k : ℕ} (M : LatentGMM d k) (hμ : M.μ = 0)
    (p ε : ℝ) [IsFiniteMeasure (gmmLaw M)] : boundaryRisk p ε (gmmLaw M) (hStar M) ≤ 0 := by
  have hconst : ∀ x x', hStar M x' = hStar M x := by
    intro x x'; simp [hStar, hμ]
  unfold boundaryRisk adversarialRisk standardRisk
  have : {xy : (Fin d → ℝ) × ℝ | ∃ x' : Fin d → ℝ, lpNorm p (x' - xy.1) ≤ ε ∧
      hStar M x' * xy.2 ≤ 0} ⊆ {xy | hStar M xy.1 * xy.2 ≤ 0} := by
    rintro ⟨x, y⟩ ⟨x', _, h⟩
    simpa [hconst x x'] using h
  have := ENNReal.toReal_mono (measure_ne_top (gmmLaw M) _) (measure_mono (μ := gmmLaw M) this)
  linarith

/-- The `ℓ2` bound `c√(2π) BR(h*) ≤ ε/σ_min(W)`. -/
lemma ell2_bound {d k : ℕ} (M : LatentGMM d k) (c : ℝ) (hc : 0 < c)
    (hM : IsStandardGenerator M.W M.φ c) (hπ0 : 0 < M.π) (hπ1 : M.π < 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    c * Real.sqrt (2 * Real.pi) * boundaryRisk 2 ε (gmmLaw M) (hStar M) ≤ ε / sigmaMin M.W := by
  obtain ⟨hk, hrank, -, -⟩ := id hM
  have hσ := sigmaMin_pos M.W hk hrank
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hφm : Measurable M.φ := hM.2.2.1.continuous.measurable
  haveI := isProbabilityMeasure_gmmLaw M hφm hπ0.le hπ1.le
  by_cases hμ : M.μ = 0
  · have h0 := br_le_zero_of_mu_zero M hμ 2 ε
    have : 0 ≤ ε / sigmaMin M.W := div_nonneg hε hσ.le
    nlinarith [mul_pos hc hs2]
  · have hm : 0 < lpNorm 2 M.μ := by
      rw [lpNorm_two_eq]
      apply Real.sqrt_pos.mpr
      rcases (dotProduct_self_nonneg' M.μ).lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hμ
    have h1 := br_le_gauss M c hc hM hπ0 hπ1 hμ ε hε
    have h2 := lpNorm_pinv_W_le M.W hk hrank M.μ
    set A := lpNorm 2 (pinv (M.W * M.W.transpose) *ᵥ (M.W *ᵥ M.μ))
    set m := lpNorm 2 M.μ
    set s := Real.sqrt (2 * Real.pi)
    calc c * s * boundaryRisk 2 ε (gmmLaw M) (hStar M)
        ≤ c * s * (ε / c * A / (s * m)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε * A / m := by field_simp
      _ ≤ ε * (m / sigmaMin M.W) / m := by gcongr
      _ = ε / sigmaMin M.W := by field_simp

/-- The boundary risk is nonnegative: the adversary can stay put. -/
lemma boundaryRisk_nonneg {d : ℕ} (P : Measure ((Fin d → ℝ) × ℝ)) [IsFiniteMeasure P]
    (p ε : ℝ) (hp : 0 < p) (hε : 0 ≤ ε) (h : (Fin d → ℝ) → ℝ) :
    0 ≤ boundaryRisk p ε P h := by
  unfold boundaryRisk adversarialRisk standardRisk
  have hsub : {xy : (Fin d → ℝ) × ℝ | h xy.1 * xy.2 ≤ 0} ⊆
      {xy | ∃ x' : Fin d → ℝ, lpNorm p (x' - xy.1) ≤ ε ∧ h x' * xy.2 ≤ 0} := by
    intro xy hxy
    refine ⟨xy.1, ?_, hxy⟩
    simpa [LatentRobust.lpNorm, hp.ne', Real.zero_rpow] using hε
  have := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (μ := P) hsub)
  linarith

end closedForm

end P2mLib.Latent

end Solutions_Lib_LatentBR

-- vendored from Solutions.Lib.LatentShift
section Solutions_Lib_LatentShift

/-! The standard Gaussian shifted by `μ` has density `exp(z·μ - ‖μ‖²/2)` with respect to the
standard Gaussian (Cameron-Martin, finite dimensions). Own proof (no port). -/

namespace P2mLib.Latent

open LatentRobust MeasureTheory ProbabilityTheory Matrix

lemma lintegral_pi_prod {k : ℕ} (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin k → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∏ i, f i (z i) ∂(Measure.pi ν) = ∏ i, ∫⁻ t, f i t ∂ν i := by
  have hind : iIndepFun (fun (i : Fin k) (ω : Fin k → ℝ) => f i (ω i)) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := f) (fun i => (hf i).aemeasurable)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun (i : Fin k) (ω : Fin k → ℝ) => f i (ω i)) hind
    (fun i => (hf i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval ν i).lintegral_comp (hf i)

/-- One dimension: `N(m, 1)` has density `exp(t m - m²/2)` with respect to `N(0, 1)`. -/
lemma gaussianReal_withDensity_shift (m : ℝ) :
    (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (Real.exp (t * m - m ^ 2 / 2))) =
      gaussianReal m 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring


/-- Cameron-Martin in finite dimension: `N(μ, I)` has density `exp(z·μ - ‖μ‖²/2)` with respect
to `N(0, I)`. -/
lemma stdNormal_map_add (k : ℕ) (μ : Fin k → ℝ) :
    (stdNormal k).map (fun g => μ + g) =
      (stdNormal k).withDensity (fun z => ENNReal.ofReal (Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2))) := by
  set Di : Fin k → ℝ → ENNReal := fun i t => ENNReal.ofReal (Real.exp (t * μ i - μ i ^ 2 / 2))
    with hDi
  have hDim : ∀ i, Measurable (Di i) := fun i => by simp only [hDi]; fun_prop
  have hD : ∀ z : Fin k → ℝ,
      ENNReal.ofReal (Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2)) = ∏ i, Di i (z i) := by
    intro z
    have : z ⬝ᵥ μ - μ ⬝ᵥ μ / 2 = ∑ i, (z i * μ i - μ i ^ 2 / 2) := by
      simp [dotProduct, Finset.sum_sub_distrib, Finset.sum_div, sq]
    rw [this, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  have hA : Measure.pi (fun i => gaussianReal (μ i) 1) =
      (stdNormal k).withDensity (fun z => ENNReal.ofReal (Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2))) := by
    apply Measure.pi_eq
    intro s hs
    have hm : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
    rw [withDensity_apply _ hm, ← lintegral_indicator hm]
    have : ∀ z : Fin k → ℝ, (Set.pi Set.univ s).indicator
        (fun z => ENNReal.ofReal (Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2))) z =
        ∏ i, (s i).indicator (Di i) (z i) := by
      intro z
      by_cases h : ∀ i, z i ∈ s i
      · rw [Set.indicator_of_mem (by simpa using h), hD]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i) _).symm
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        rw [Set.indicator_of_notMem (by simpa using ⟨i, hi⟩)]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    simp_rw [this]
    unfold stdNormal
    rw [lintegral_pi_prod _ (fun i => (s i).indicator (Di i)) fun i => (hDim i).indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]
    simp only [hDi]
    rw [gaussianReal_withDensity_shift]
  have hB : Measure.pi (fun i => gaussianReal (μ i) 1) = (stdNormal k).map (fun g => μ + g) := by
    apply Measure.pi_eq
    intro s hs
    have hm : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply (measurable_const_add μ) hm]
    have : (fun g : Fin k → ℝ => μ + g) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i => (fun t => μ i + t) ⁻¹' s i) := by
      ext g; simp
    rw [this]
    unfold stdNormal
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply (measurable_const_add (μ i)) (hs i), gaussianReal_map_const_add]
    simp
  rw [← hB, hA]

end P2mLib.Latent

end Solutions_Lib_LatentShift

-- vendored from Solutions.Lib.LatentBayes
section Solutions_Lib_LatentBayes

/-! Bayes optimality of the closed-form classifiers (Corollary 2.3 of arXiv:2110.11950): the
regression function of the two latent models, fed to Proposition 2.2. Own proofs (no port). -/

namespace P2mLib.Latent

open LatentRobust MeasureTheory ProbabilityTheory Matrix

section abstract

variable {d k : ℕ}

/-- A two-component law `m₁ ⊗ (+1) + m₂ ⊗ (-1)` pushed through `G` has regression function `η`
when `m₁` has density `η ∘ G` with respect to `m₁ + m₂`. -/
lemma regression_of_density (G : (Fin k → ℝ) → (Fin d → ℝ)) (hG : Measurable G)
    (m₁ m₂ : Measure (Fin k → ℝ)) (η : (Fin d → ℝ) → ℝ) (hη : Measurable η)
    (h : m₁ = (m₁ + m₂).withDensity (fun z => ENNReal.ofReal (η (G z)))) (A : Set (Fin d → ℝ))
    (hA : MeasurableSet A) :
    (m₁.map (fun z => (G z, (1 : ℝ))) + m₂.map (fun z => (G z, (-1 : ℝ)))) (A ×ˢ {(1 : ℝ)}) =
      ∫⁻ x in A, ENNReal.ofReal (η x) ∂((m₁.map (fun z => (G z, (1 : ℝ))) +
        m₂.map (fun z => (G z, (-1 : ℝ)))).map Prod.fst) := by
  have hm1 : Measurable fun z => (G z, (1 : ℝ)) := hG.prodMk measurable_const
  have hm2 : Measurable fun z => (G z, (-1 : ℝ)) := hG.prodMk measurable_const
  have hAs : MeasurableSet (A ×ˢ ({(1 : ℝ)} : Set ℝ)) := hA.prod (measurableSet_singleton _)
  rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hm1,
    Measure.map_map measurable_fst hm2]
  change _ = ∫⁻ x in A, _ ∂(m₁.map G + m₂.map G)
  rw [← Measure.map_add _ _ hG, setLIntegral_map hA hη.ennreal_ofReal hG]
  rw [Measure.add_apply, Measure.map_apply hm1 hAs, Measure.map_apply hm2 hAs]
  have e1 : (fun z => (G z, (1 : ℝ))) ⁻¹' (A ×ˢ {(1 : ℝ)}) = G ⁻¹' A := by
    ext z; simp
  have e2 : (fun z => (G z, (-1 : ℝ))) ⁻¹' (A ×ˢ {(1 : ℝ)}) = ∅ := by
    ext z; simp; intro _; norm_num
  rw [e1, e2, measure_empty, add_zero]
  conv_lhs => rw [h]
  rw [withDensity_apply _ (hG hA)]

end abstract


lemma measurable_dotProduct_left {n : ℕ} (β : Fin n → ℝ) : Measurable fun v : Fin n → ℝ => β ⬝ᵥ v := by
  unfold dotProduct; fun_prop

lemma measurable_dotProduct_right {n : ℕ} (β : Fin n → ℝ) : Measurable fun v : Fin n → ℝ => v ⬝ᵥ β := by
  unfold dotProduct; fun_prop

section glm

variable {d k : ℕ}

/-- Corollary 2.3, clause 2: the closed-form classifier of the latent GLM is Bayes optimal. -/
lemma glm_bayes {c : ℝ} (hc : 0 < c) (N : LatentGLM d k) (hN : IsStandardGenerator N.W N.φ c)
    (hmono : Monotone N.f) (hf : ∀ t, 0 ≤ N.f t ∧ N.f t ≤ 1)
    (h : (Fin d → ℝ) → ℝ) (hmeas : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk (glmLaw N) (hStarGLM N) ≤ standardRisk (glmLaw N) h := by
  obtain ⟨_hk, hrank, hdiff, hd⟩ := hN
  have hφm : Measurable N.φ := hdiff.continuous.measurable
  have hfm : Measurable N.f := hmono.measurable
  set γ := stdNormal k
  set β := N.β
  set W := N.W
  let G := latentFeature W N.φ
  have hG : Measurable G := measurable_latentFeature W hφm
  let d₁ : (Fin k → ℝ) → ENNReal := fun z => ENNReal.ofReal (N.f (z ⬝ᵥ β))
  let d₂ : (Fin k → ℝ) → ENNReal := fun z => ENNReal.ofReal (1 - N.f (z ⬝ᵥ β))
  have hdot : Measurable fun z : Fin k → ℝ => z ⬝ᵥ β := by
    unfold dotProduct; fun_prop
  have hd₁ : Measurable d₁ := (hfm.comp hdot).ennreal_ofReal
  have hd₂ : Measurable d₂ := (measurable_const.sub (hfm.comp hdot)).ennreal_ofReal
  set m₁ := γ.withDensity d₁ with hm₁
  set m₂ := γ.withDensity d₂ with hm₂
  have hsum : m₁ + m₂ = γ := by
    rw [hm₁, hm₂, ← withDensity_add_left hd₁]
    convert withDensity_one (μ := γ) using 2
    funext z
    simp only [d₁, d₂, Pi.add_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_add (hf _).1 (by linarith [(hf (z ⬝ᵥ β)).2])]
    simp
  have hP : glmLaw N = m₁.map (fun z => (G z, (1 : ℝ))) + m₂.map (fun z => (G z, (-1 : ℝ))) := rfl
  have hm1 : Measurable fun z => (G z, (1 : ℝ)) := hG.prodMk measurable_const
  have hm2 : Measurable fun z => (G z, (-1 : ℝ)) := hG.prodMk measurable_const
  have hprob : IsProbabilityMeasure (glmLaw N) := by
    constructor
    rw [hP, Measure.add_apply, Measure.map_apply hm1 MeasurableSet.univ,
      Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
      ← Measure.add_apply, hsum, measure_univ]
  have hlabel : ∀ᵐ xy ∂(glmLaw N), xy.2 = 1 ∨ xy.2 = -1 := by
    have hNm : MeasurableSet {xy : (Fin d → ℝ) × ℝ | xy.2 ≠ 1 ∧ xy.2 ≠ -1} :=
      (measurable_snd (measurableSet_singleton (1 : ℝ)).compl).inter
        (measurable_snd (measurableSet_singleton (-1 : ℝ)).compl)
    rw [ae_iff]
    have : {a : (Fin d → ℝ) × ℝ | ¬(a.2 = 1 ∨ a.2 = -1)} =
        {xy | xy.2 ≠ 1 ∧ xy.2 ≠ -1} := by ext; simp
    rw [this, hP, Measure.add_apply, Measure.map_apply hm1 hNm, Measure.map_apply hm2 hNm]
    simp
  set ρ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => Function.invFun N.φ (x i) with hρ
  have hρm : Measurable ρ := measurable_pi_iff.mpr fun i =>
    (measurable_invFun_phi hc hdiff hd).comp (measurable_pi_apply i)
  set η : (Fin d → ℝ) → ℝ :=
    fun x => N.f (β ⬝ᵥ ((W.transpose * W)⁻¹.mulVec (W.transpose.mulVec (ρ x)))) with hη
  have hηm : Measurable η := by
    apply hfm.comp
    exact (measurable_dotProduct_left β).comp
      ((Continuous.matrix_mulVec continuous_const
        (Continuous.matrix_mulVec continuous_const continuous_id)).measurable.comp hρm)
  have hηG : ∀ z, η (G z) = N.f (z ⬝ᵥ β) := by
    intro z
    have e : ρ (G z) = W *ᵥ z := rho_latentFeature hc hd W z
    simp only [hη]
    have e2 := inv_gram_mulVec W hrank z
    rw [← Matrix.mulVec_mulVec] at e2
    rw [e, e2, dotProduct_comm]
  have hdens : m₁ = (m₁ + m₂).withDensity (fun z => ENNReal.ofReal (η (G z))) := by
    rw [hsum]
    simp only [hηG]
    rfl
  have hreg := fun A hA => regression_of_density G hG m₁ m₂ η hηm hdens A hA
  exact proposition_2_2 (glmLaw N) hlabel η hηm (fun x => (hf _).1) (fun x => (hf _).2) hreg
    h hmeas hh

end glm


section gmm

variable {d k : ℕ}

lemma key_identity (π u c : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) :
    (π * Real.exp (u - c) + (1 - π) * Real.exp (-u - c)) *
        (π * Real.exp u / (π * Real.exp u + (1 - π) * Real.exp (-u))) = π * Real.exp (u - c) := by
  have h1 : 0 < 1 - π := by linarith
  have := Real.exp_pos u; have := Real.exp_pos (-u); have := Real.exp_pos c
  have hd : 0 < π * Real.exp u + (1 - π) * Real.exp (-u) := by positivity
  rw [Real.exp_sub, sub_eq_add_neg (-u) c, Real.exp_add, Real.exp_neg c]
  field_simp

lemma sgn_congr_of_iff {t u : ℝ} (h : 0 < t ↔ 0 < u) : sgn t = sgn u := by
  unfold sgn; simp [h]

/-- Corollary 2.3, clause 1: the closed-form classifier of the latent GMM is Bayes optimal. -/
lemma gmm_bayes {c : ℝ} (hc : 0 < c) (M : LatentGMM d k) (hM : IsStandardGenerator M.W M.φ c)
    (hπ0 : 0 < M.π) (hπ1 : M.π < 1)
    (h : (Fin d → ℝ) → ℝ) (hmeas : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk (gmmLaw M) (hStar M) ≤ standardRisk (gmmLaw M) h := by
  obtain ⟨_hk, hrank, hdiff, hd⟩ := hM
  have hφm : Measurable M.φ := hdiff.continuous.measurable
  have hprob := isProbabilityMeasure_gmmLaw M hφm hπ0.le hπ1.le
  set γ := stdNormal k
  set W := M.W
  set μ := M.μ
  set π := M.π
  let G := latentFeature W M.φ
  have hG : Measurable G := measurable_latentFeature W hφm
  let m₁ : Measure (Fin k → ℝ) := ENNReal.ofReal π • γ.map (fun g => μ + g)
  let m₂ : Measure (Fin k → ℝ) := ENNReal.ofReal (1 - π) • γ.map (fun g => -μ + g)
  have hP : gmmLaw M = m₁.map (fun z => (G z, (1 : ℝ))) + m₂.map (fun z => (G z, (-1 : ℝ))) := by
    have hm1 : Measurable fun z => (G z, (1 : ℝ)) := hG.prodMk measurable_const
    have hm2 : Measurable fun z => (G z, (-1 : ℝ)) := hG.prodMk measurable_const
    simp only [m₁, m₂, Measure.map_smul]
    rw [Measure.map_map hm1 (measurable_const_add μ), Measure.map_map hm2 (measurable_const_add _)]
    rfl
  have hm1 : Measurable fun z => (G z, (1 : ℝ)) := hG.prodMk measurable_const
  have hm2 : Measurable fun z => (G z, (-1 : ℝ)) := hG.prodMk measurable_const
  have hlabel : ∀ᵐ xy ∂(gmmLaw M), xy.2 = 1 ∨ xy.2 = -1 := by
    have hNm : MeasurableSet {xy : (Fin d → ℝ) × ℝ | xy.2 ≠ 1 ∧ xy.2 ≠ -1} :=
      (measurable_snd (measurableSet_singleton (1 : ℝ)).compl).inter
        (measurable_snd (measurableSet_singleton (-1 : ℝ)).compl)
    rw [ae_iff]
    have : {a : (Fin d → ℝ) × ℝ | ¬(a.2 = 1 ∨ a.2 = -1)} =
        {xy | xy.2 ≠ 1 ∧ xy.2 ≠ -1} := by ext; simp
    rw [this, hP, Measure.add_apply, Measure.map_apply hm1 hNm, Measure.map_apply hm2 hNm]
    simp
  set a := pinv (W * Wᵀ) *ᵥ (W *ᵥ μ) with ha
  set q := logOdds M with hq
  set ρ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => Function.invFun M.φ (x i) with hρ
  have hρm : Measurable ρ := measurable_pi_iff.mpr fun i =>
    (measurable_invFun_phi hc hdiff hd).comp (measurable_pi_apply i)
  set s : (Fin d → ℝ) → ℝ := fun x => ρ x ⬝ᵥ a with hs
  have hsm : Measurable s := (measurable_dotProduct_right a).comp hρm
  have hsG : ∀ z, s (G z) = z ⬝ᵥ μ := fun z => by
    have e : ρ (G z) = W *ᵥ z := rho_latentFeature hc hd W z
    simp only [hs, e, ha]
    exact dot_W_pinv W hrank z μ
  -- the regression function
  set η : (Fin d → ℝ) → ℝ := fun x =>
    π * Real.exp (s x) / (π * Real.exp (s x) + (1 - π) * Real.exp (-s x)) with hη
  have hηm : Measurable η := by
    simp only [hη]
    have := hsm
    fun_prop
  have hden : ∀ t : ℝ, 0 < π * Real.exp t + (1 - π) * Real.exp (-t) := fun t => by
    have := Real.exp_pos t; have := Real.exp_pos (-t)
    have h1 : 0 < 1 - π := by linarith
    positivity
  -- hStar is `sgn (η - 1/2)`
  have hstar : hStar M = fun x => sgn (η x - 1 / 2) := by
    funext x
    show sgn (s x - q / 2) = _
    apply sgn_congr_of_iff
    have hd' := hden (s x)
    have h1 : 0 < 1 - π := by linarith
    have e1 : η x - 1 / 2 = (π * Real.exp (s x) - (1 - π) * Real.exp (-s x)) /
        (2 * (π * Real.exp (s x) + (1 - π) * Real.exp (-s x))) := by
      simp only [hη]; field_simp; ring
    rw [e1, div_pos_iff_of_pos_right (by positivity), sub_pos]
    have hqd : q = Real.log ((1 - π) / π) := by rw [hq]; rfl
    have hpos : 0 < (1 - π) / π := by positivity
    set E := Real.exp (s x) with hE
    set Em := Real.exp (-s x) with hEm
    have hE0 : 0 < E := Real.exp_pos _
    have hEm0 : 0 < Em := Real.exp_pos _
    have hEE : E * Em = 1 := by rw [hE, hEm, ← Real.exp_add]; simp
    have h2s : Real.exp (2 * s x) = E * E := by rw [two_mul, Real.exp_add]
    constructor
    · intro h
      have h2 : q < 2 * s x := by linarith
      have h3 := (Real.log_lt_iff_lt_exp hpos).mp (hqd ▸ h2)
      rw [h2s, div_lt_iff₀ hπ0] at h3
      nlinarith [mul_lt_mul_of_pos_right h3 hEm0]
    · intro h
      have h3 : (1 - π) < E * E * π := by
        nlinarith [mul_lt_mul_of_pos_right h hE0]
      have h4 : (1 - π) / π < Real.exp (2 * s x) := by
        rw [h2s, div_lt_iff₀ hπ0]; exact h3
      have := (Real.log_lt_iff_lt_exp hpos).mpr h4
      linarith [hqd ▸ this]
  -- densities of the two components with respect to `γ`
  set D₁ : (Fin k → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (π * Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2)) with hD₁
  set D₂ : (Fin k → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal ((1 - π) * Real.exp (-(z ⬝ᵥ μ) - μ ⬝ᵥ μ / 2)) with hD₂
  have hD₁m : Measurable D₁ := by
    simp only [hD₁]
    have := measurable_dotProduct_right μ
    fun_prop
  have hD₂m : Measurable D₂ := by
    simp only [hD₂]
    have := measurable_dotProduct_right μ
    fun_prop
  have hm₁ : m₁ = γ.withDensity D₁ := by
    simp only [m₁]
    rw [stdNormal_map_add, ← withDensity_smul _ (by
      have := measurable_dotProduct_right μ
      fun_prop)]
    congr 1
    funext z
    simp only [hD₁, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_mul hπ0.le]
  have hm₂ : m₂ = γ.withDensity D₂ := by
    simp only [m₂]
    rw [stdNormal_map_add, ← withDensity_smul _ (by
      have := measurable_dotProduct_right (-μ)
      fun_prop)]
    congr 1
    funext z
    simp only [hD₂, Pi.smul_apply, smul_eq_mul, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [ENNReal.ofReal_mul (by linarith)]
  have hdens : m₁ = (m₁ + m₂).withDensity (fun z => ENNReal.ofReal (η (G z))) := by
    rw [hm₁, hm₂, ← withDensity_add_left hD₁m, ← withDensity_mul _ (hD₁m.add hD₂m)
      (by simp only [hη]; have := hsm; have := hG; fun_prop)]
    congr 1
    funext z
    simp only [Pi.mul_apply, Pi.add_apply, hD₁, hD₂, hη, hsG]
    have hn1 : 0 ≤ π * Real.exp (z ⬝ᵥ μ - μ ⬝ᵥ μ / 2) := by positivity
    have hn2 : 0 ≤ (1 - π) * Real.exp (-(z ⬝ᵥ μ) - μ ⬝ᵥ μ / 2) := by
      have : 0 < 1 - π := by linarith
      positivity
    have hd := hden (z ⬝ᵥ μ)
    rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_mul (add_nonneg hn1 hn2)]
    congr 1
    exact (key_identity π (z ⬝ᵥ μ) (μ ⬝ᵥ μ / 2) hπ0 hπ1).symm
  have hreg := fun A hA => regression_of_density G hG m₁ m₂ η hηm hdens A hA
  have hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    have hd' := hden (s x)
    have h1 : 0 < 1 - π := by linarith
    have := Real.exp_pos (s x); have := Real.exp_pos (-s x)
    constructor
    · simp only [hη]; positivity
    · simp only [hη]
      rw [div_le_one hd']
      nlinarith [mul_pos h1 (Real.exp_pos (-s x))]
  rw [hP] at hprob hlabel ⊢
  rw [hstar]
  exact proposition_2_2 (m₁.map (fun z => (G z, (1 : ℝ))) + m₂.map (fun z => (G z, (-1 : ℝ))))
    hlabel η hηm (fun x => (hη01 x).1) (fun x => (hη01 x).2) hreg h hmeas hh

end gmm

end P2mLib.Latent

end Solutions_Lib_LatentBayes

open LatentRobust in
theorem solution {d k : ℕ} (c : ℝ) (hc : 0 < c) :
    (∀ M : LatentGMM d k, IsStandardGenerator M.W M.φ c → 0 < M.π → M.π < 1 →
      ∀ h : (Fin d → ℝ) → ℝ, Measurable h → (∀ x, h x = 1 ∨ h x = -1) →
        standardRisk (gmmLaw M) (hStar M) ≤ standardRisk (gmmLaw M) h) ∧
    (∀ N : LatentGLM d k, IsStandardGenerator N.W N.φ c → Monotone N.f →
      (∀ t, 0 ≤ N.f t ∧ N.f t ≤ 1) →
      ∀ h : (Fin d → ℝ) → ℝ, Measurable h → (∀ x, h x = 1 ∨ h x = -1) →
        standardRisk (glmLaw N) (hStarGLM N) ≤ standardRisk (glmLaw N) h) :=
  ⟨fun M hM hπ0 hπ1 h hm hh => P2mLib.Latent.gmm_bayes hc M hM hπ0 hπ1 h hm hh,
   fun N hN hmono hf h hm hh => P2mLib.Latent.glm_bayes hc N hN hmono hf h hm hh⟩
