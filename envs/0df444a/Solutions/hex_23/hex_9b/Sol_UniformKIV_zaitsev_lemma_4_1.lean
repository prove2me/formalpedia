-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:28:58.640131+00:00
-- url     : https://prove2.me/submissions/b2918260-a16a-4c84-a4a0-2a9a9547ff10

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
import Theorems.hex_fb.hex_0b.Thm_UniformKIV_gaussDens_fourier


-- ===== Z21A =====
section SZ21A

open MeasureTheory UniformKIV

namespace Z21

lemma intg {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) a).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hb.mono fun y hy => hC y (mem_closedBall_zero_iff.2 hy))

lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
    (hf : Integrable (fun x => f x * f x) μ) (hh : Integrable (fun x => h x * h x) μ)
    (hfh : Integrable (fun x => f x * h x) μ) :
    |∫ x, f x * h x ∂μ| ≤ Real.sqrt (∫ x, f x * f x ∂μ) * Real.sqrt (∫ x, h x * h x ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => mul_self_nonneg _)]
  apply Real.abs_le_sqrt
  have key : ∀ t : ℝ, 0 ≤ (∫ x, h x * h x ∂μ) * (t * t) + (-2 * ∫ x, f x * h x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have e : ∀ x, (f x - t * h x) * (f x - t * h x) =
        f x * f x + (-2 * t) * (f x * h x) + (t * t) * (h x * h x) := fun x => by ring
    have : ∫ x, (f x - t * h x) * (f x - t * h x) ∂μ = (∫ x, h x * h x ∂μ) * (t * t) +
        (-2 * ∫ x, f x * h x ∂μ) * t + ∫ x, f x * f x ∂μ := by
      simp_rw [e]
      have i1 : Integrable (fun x => f x * f x + -2 * t * (f x * h x)) μ := hf.add (hfh.const_mul _)
      rw [integral_add i1 (hh.const_mul _), integral_add hf (hfh.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← this]; exact integral_nonneg fun x => mul_self_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

lemma inner_eq_sum {k : ℕ} (u z : EuclideanSpace ℝ (Fin k)) : inner ℝ u z = ∑ i, u i * z i := by
  simp [PiLp.inner_apply, mul_comm]

lemma qf_eq {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (m u w : EuclideanSpace ℝ (Fin k))
    (hi : ∀ i j, Integrable (fun y : EuclideanSpace ℝ (Fin k) => G y * ((y i - m i) * (y j - m j))) μ) :
    quadForm (fun i j => ∫ y, G y * ((y i - m i) * (y j - m j)) ∂μ) u w =
      ∫ y, G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) ∂μ := by
  have e : ∀ y : EuclideanSpace ℝ (Fin k), G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) =
      ∑ i, ∑ j, (u i * w j) * (G y * ((y i - m i) * (y j - m j))) := by
    intro y
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

lemma tilt_integral {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin k) → F) :
    ∫ y, f y ∂(tilt ν v) =
      ∫ y, (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) • f y ∂ν := by
  unfold tilt
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin k) =>
      Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) :=
    (continuous_real_toNNReal.comp (by fun_prop)).measurable
  rw [show (fun y : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν)) =
      fun y => ((Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) : NNReal) :
        ENNReal) from rfl]
  rw [integral_withDensity_eq_integral_smul hm]
  congr 1; ext y
  rw [NNReal.smul_def, Real.coe_toNNReal _
    (div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]

lemma exp3 (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - 1 - x - x * x / 2| ≤ |x| * (x * x) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  rw [show Real.exp x - 1 - x - x * x / 2 = Real.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial by
    simp [Finset.sum_range_succ, Nat.factorial]; ring]
  refine h.trans ?_
  have e1 : |x| ^ 3 = |x| * (x * x) := by
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ = |x| * (x * x) := by rw [sq_abs]; ring
  rw [e1]; norm_num [Nat.factorial]
  have : 0 ≤ |x| * (x * x) := mul_nonneg (abs_nonneg x) (mul_self_nonneg x)
  linarith

end Z21

end SZ21A


-- ===== Z61A =====
section SZ61A

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z61

lemma qf_sum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u w = ∑ i, ∑ j, u i * M i j * w j := by
  simp [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Variational comparison of inverse quadratic forms. -/
lemma qf_inv_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hBs : B.IsSymm)
    (hB : ∀ u, 0 ≤ quadForm B u u) (hBd : IsUnit B.det) (hAd : IsUnit A.det) {lam : ℝ}
    (hl : 0 < lam) (hAB : ∀ u, lam * quadForm B u u ≤ quadForm A u u)
    (x : EuclideanSpace ℝ (Fin k)) :
    quadForm A⁻¹ x x ≤ lam⁻¹ * quadForm B⁻¹ x x := by
  set X := WithLp.ofLp x
  set y := A⁻¹ *ᵥ X with hy
  set z := B⁻¹ *ᵥ X with hz
  have hAy : A *ᵥ y = X := by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAd, Matrix.one_mulVec]
  have hBz : B *ᵥ z = X := by rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mulVec]
  have e1 : quadForm A⁻¹ x x = X ⬝ᵥ y := rfl
  have e2 : quadForm B⁻¹ x x = X ⬝ᵥ z := rfl
  have h1 := hAB (WithLp.toLp 2 y)
  have eA : quadForm A (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ X := by
    show y ⬝ᵥ (A *ᵥ y) = _; rw [hAy]
  have eB : quadForm B (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ (B *ᵥ y) := rfl
  rw [eA, eB] at h1
  have h2 := hB (WithLp.toLp 2 (lam • y - z))
  have hsym : z ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ X := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBs.eq, hBz, dotProduct_comm]
  have eq2 : quadForm B (WithLp.toLp 2 (lam • y - z)) (WithLp.toLp 2 (lam • y - z)) =
      lam ^ 2 * (y ⬝ᵥ (B *ᵥ y)) - 2 * lam * (y ⬝ᵥ X) + X ⬝ᵥ z := by
    show (lam • y - z) ⬝ᵥ (B *ᵥ (lam • y - z)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBz, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym,
      dotProduct_comm z X, dotProduct_comm y X]
    simp only [smul_eq_mul]; ring
  rw [eq2] at h2
  rw [e1, e2, dotProduct_comm X y]
  have h3 : lam * (lam * (y ⬝ᵥ (B *ᵥ y))) ≤ lam * (y ⬝ᵥ X) := mul_le_mul_of_nonneg_left h1 hl.le
  have h4 : lam * (y ⬝ᵥ X) ≤ X ⬝ᵥ z := by nlinarith
  rw [le_inv_mul_iff₀ hl]; exact h4

lemma inv_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hA : IsUnit A.det) :
    A⁻¹ (Fin.last m) (Fin.last m) =
      (A.submatrix Fin.castSucc Fin.castSucc).det / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
    Matrix.det_succ_row (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)) (Fin.last m),
    Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1) (Fin.last m)
      (Fin.castSucc i) = 0 := fun i => by
    simp [Matrix.updateRow_self, Pi.single_apply, (Fin.castSucc_lt_last i).ne]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.updateRow_self,
    Pi.single_eq_same, mul_one, Fin.succAbove_last, Fin.val_last]
  have h2 : (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)).submatrix Fin.castSucc
      Fin.castSucc = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; simp [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
  rw [h2, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, Ring.inverse_eq_inv', smul_eq_mul,
    div_eq_inv_mul]

lemma qf_snoc0 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0)) =
      quadForm (M.submatrix Fin.castSucc Fin.castSucc) u u := by
  rw [qf_sum, qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]

lemma qf_last {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t)) =
      t ^ 2 * M (Fin.last m) (Fin.last m) := by
  rw [qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]; ring

lemma qf_diag {k : ℕ} (d : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) x x = ∑ i, d i * x i ^ 2 := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; ring

lemma inv_diag {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [hd i]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma isUnit_det_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {s : ℝ} (hs : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := hM (WithLp.toLp 2 v)
  have h2 : quadForm M (WithLp.toLp 2 v) (WithLp.toLp 2 v) = 0 := by
    show v ⬝ᵥ (M *ᵥ v) = 0; rw [hv, dotProduct_zero]
  have h3 : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ := by
    rw [norm_pos_iff]; intro h; apply hv0
    have := congrArg WithLp.ofLp h; simpa using this
  rw [h2] at h1
  have : 0 < s * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
  linarith

lemma qf_add_smul_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u = quadForm A u u + c * ‖u‖ ^ 2 := by
  have e : quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u =
      quadForm A u u + quadForm (Matrix.diagonal fun _ => c) u u := by
    simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
    congr 2
    rw [show c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal fun _ => c by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]]
  rw [e, qf_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp [Real.norm_eq_abs, sq_abs]

lemma smoothCov_isSymm {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ) :
    (smoothCov ν β).IsSymm := by
  unfold smoothCov
  refine Matrix.IsSymm.add ?_ (Matrix.isSymm_one.smul _)
  ext i j
  simp only [Matrix.transpose_apply, covMat]
  congr 1; funext y; ring

lemma det_pos_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hs : M.IsSymm) {s : ℝ} (hs0 : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : 0 < M.det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · show Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · have h1 := hM (WithLp.toLp 2 x)
    have h3 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ := by
      rw [norm_pos_iff]; intro h; apply hx
      have := congrArg WithLp.ofLp h; simpa using this
    have h2 : quadForm M (WithLp.toLp 2 x) (WithLp.toLp 2 x) = star x ⬝ᵥ (M *ᵥ x) := by
      simp [quadForm]
    have : 0 < s * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
    linarith

lemma qf_diag2 {k : ℕ} (d : Fin k → ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) u w = ∑ i, d i * u i * w i := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; left; ring

end Z61

end SZ61A


-- ===== Z41B =====
section SZ41B

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma rdot' {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma qf_iso {k : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm (c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u = c * ‖u‖ ^ 2 := by
  unfold quadForm
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← rdot',
    real_inner_self_eq_norm_sq]

lemma kernel_eq {k : ℕ} {β : ℝ} (hβ : β ≠ 0) (z : EuclideanSpace ℝ (Fin k)) :
    (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k * Real.exp (-‖z‖ ^ 2 / (2 * β ^ 2)) =
      gaussDens (β ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) z := by
  have hb2 : 0 < β ^ 2 := by positivity
  have hinv : (β ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = (β ^ 2)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hb2.ne', one_smul]
  have hdet : (β ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)).det = (β ^ 2) ^ k := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hsq : Real.sqrt ((2 * Real.pi) ^ k * (β ^ 2) ^ k) = (Real.sqrt (2 * Real.pi) * |β|) ^ k := by
    rw [← mul_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), abs_mul_abs_self, sq]
  unfold gaussDens
  rw [hinv, qf_iso, hdet, hsq, div_eq_mul_inv, mul_comm, inv_pow]
  congr 2
  field_simp

end Z41

namespace Z41

lemma integrable_exp_sq' {k : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin k) => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin k))
    (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [show -(b : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

lemma charFun_sum {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (n : ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    ∫ y : Fin n → EuclideanSpace ℝ (Fin k),
        Complex.exp (((inner ℝ t ((Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ) : ℂ) * Complex.I)
          ∂(Measure.pi fun _ : Fin n => ν) = (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n := by
  have e : ∀ y : Fin n → EuclideanSpace ℝ (Fin k),
      Complex.exp (((inner ℝ t ((Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((inner ℝ (y i) ((Real.sqrt n)⁻¹ • t) : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    rw [inner_smul_right, inner_sum, ← Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    congr 1
    funext i
    rw [inner_smul_right, real_inner_comm]
    push_cast; ring
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun _ y =>
    Complex.exp (((inner ℝ y ((Real.sqrt n)⁻¹ • t) : ℝ) : ℂ) * Complex.I))]
  simp only [← charFun_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem p_fourier {k : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin k)) :
    ((smoothDensity n ν β x : ℝ) : ℂ) = (((2 * Real.pi) ^ k : ℝ) : ℂ)⁻¹ *
      ∫ t : EuclideanSpace ℝ (Fin k),
        Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n *
          ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) := by
  have hb2 : 0 < β ^ 2 := by positivity
  have hPD : (β ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := Matrix.PosDef.one.smul hb2
  unfold smoothDensity
  rw [← integral_complex_ofReal]
  simp_rw [kernel_eq hβ, UniformKIV.gaussDens_fourier hPD, qf_iso]
  rw [integral_const_mul]
  congr 1
  set F : (Fin n → EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k) → ℂ := fun y t =>
    Complex.exp (-((inner ℝ t (x - (Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) with hF
  have hcont : Continuous (Function.uncurry F) := by
    simp only [hF, Function.uncurry]
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((Measure.pi fun _ : Fin n => ν).prod (volume : Measure (EuclideanSpace ℝ (Fin k)))) := by
    have hg := ((integrable_exp_sq' (k := k) (b := β ^ 2 / 2) (by positivity)).comp_snd
      (Measure.pi fun _ : Fin n => ν))
    refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [hF, Function.uncurry, norm_mul]
    rw [show -(((inner ℝ p.2 (x - (Real.sqrt n)⁻¹ • ∑ i, p.1 i)) : ℝ) : ℂ) * Complex.I =
      ((-(inner ℝ p.2 (x - (Real.sqrt n)⁻¹ • ∑ i, p.1 i)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply le_of_eq; congr 1; ring
  rw [integral_integral_swap hint]
  congr 1
  funext t
  have e : ∀ y : Fin n → EuclideanSpace ℝ (Fin k), F y t =
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp (((inner ℝ t ((Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ) : ℂ) * Complex.I) := by
    intro y
    simp only [hF]
    rw [inner_sub_right]
    rw [show -(((inner ℝ t x - inner ℝ t ((Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ)) : ℂ) * Complex.I =
      -((inner ℝ t x : ℝ) : ℂ) * Complex.I +
        ((inner ℝ t ((Real.sqrt n)⁻¹ • ∑ i, y i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, charFun_sum]
  ring

end Z41

end SZ41B


-- ===== Z41C =====
section SZ41C

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma pow_diff (z w : ℂ) {M : ℝ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ n * ‖z - w‖ * M ^ (n - 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [e]
    calc ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖ ≤ ‖z‖ * ‖z ^ n - w ^ n‖ + ‖z - w‖ * ‖w‖ ^ n := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * (n * ‖z - w‖ * M ^ (n - 1)) + ‖z - w‖ * M ^ n := by
          gcongr
      _ = (n + 1 : ℕ) * ‖z - w‖ * M ^ (n + 1 - 1) := by
          rcases n with _ | n
          · simp
          · push_cast
            ring

lemma exp_quad {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    |Real.exp (-q / 2) - (1 - q / 2)| ≤ 3 / 16 * q ^ 2 := by
  have h := Real.exp_bound (x := -q / 2) (by rw [abs_le]; constructor <;> linarith) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ] at h
  have e2 : Real.exp (-q / 2) - (1 - q / 2) = Real.exp (-q / 2) - (1 + -q / 2) := by ring
  rw [e2]
  calc _ ≤ (-q / 2) ^ 2 * (3 / (2 * 2)) := h
    _ = 3 / 16 * q ^ 2 := by ring

lemma covq_eq {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) (s : EuclideanSpace ℝ (Fin k)) :
    quadForm (covMat ν) s s = ∫ y, inner ℝ y s ^ 2 ∂ν := by
  have h := Z21.qf_eq ν (fun _ => 1) (meanVec ν) s s (fun i j => Z21.intg hb (by fun_prop))
  simp only [one_mul] at h
  unfold covMat; rw [h]
  have hm : meanVec ν = 0 := h0
  rw [hm]
  congr 1; funext y; rw [sub_zero, real_inner_comm, sq]

lemma covq_le {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) (s : EuclideanSpace ℝ (Fin k)) :
    0 ≤ quadForm (covMat ν) s s ∧ quadForm (covMat ν) s s ≤ a ^ 2 * ‖s‖ ^ 2 := by
  rw [covq_eq hb h0]
  refine ⟨integral_nonneg fun y => sq_nonneg _, ?_⟩
  have : ∫ y, inner ℝ y s ^ 2 ∂ν ≤ ∫ _y, a ^ 2 * ‖s‖ ^ 2 ∂ν := by
    apply integral_mono_ae (Z21.intg hb (by fun_prop)) (integrable_const _)
    filter_upwards [hb] with y hy
    have h1 := abs_real_inner_le_norm y s
    have h2 : |inner ℝ y s| ≤ a * ‖s‖ := h1.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    calc inner ℝ y s ^ 2 = |inner ℝ y s| ^ 2 := (sq_abs _).symm
      _ ≤ (a * ‖s‖) ^ 2 := by gcongr
      _ = a ^ 2 * ‖s‖ ^ 2 := by ring
  simpa using this

end Z41

namespace Z41

lemma cexp_taylor3 (z : ℝ) (hz : |z| ≤ 1) :
    ‖Complex.exp ((z : ℂ) * Complex.I) - (1 + (z : ℂ) * Complex.I - (z : ℂ) ^ 2 / 2)‖ ≤ |z| ^ 3 / 4 := by
  have hn : ‖(z : ℂ) * Complex.I‖ ≤ 1 := by simpa using hz
  have h := Complex.exp_bound hn (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, ((z : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + (z : ℂ) * Complex.I - (z : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, mul_pow, Complex.I_sq]
    ring
  rw [e] at h
  have e2 : ‖(z : ℂ) * Complex.I‖ = |z| := by simp
  rw [e2] at h
  calc _ ≤ |z| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) := h
    _ ≤ |z| ^ 3 / 4 := by
        norm_num [Nat.factorial]
        have : 0 ≤ |z| ^ 3 := by positivity
        nlinarith

lemma cf_taylor {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) (s : EuclideanSpace ℝ (Fin k))
    (ha : 0 ≤ a) (has : a * ‖s‖ ≤ 1) :
    ‖charFun ν s - (1 - (quadForm (covMat ν) s s : ℂ) / 2)‖ ≤
      a * ‖s‖ * quadForm (covMat ν) s s / 4 := by
  rw [covq_eq hb h0]
  have i1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) => Complex.exp ((inner ℝ y s : ℂ) * Complex.I)) ν :=
    Z21.intg hb (by fun_prop)
  have i2 : Integrable (fun y : EuclideanSpace ℝ (Fin k) =>
      (1 + (inner ℝ y s : ℂ) * Complex.I - (inner ℝ y s : ℂ) ^ 2 / 2)) ν := Z21.intg hb (by fun_prop)
  have hlin : ∫ y, (inner ℝ y s : ℂ) ∂ν = 0 := by
    rw [integral_complex_ofReal]
    have : ∫ y, inner ℝ y s ∂ν = 0 := by
      have e : (fun y : EuclideanSpace ℝ (Fin k) => inner ℝ y s) = fun y => inner ℝ s y := by
        funext y; exact real_inner_comm _ _
      rw [e, integral_inner (f := fun y : EuclideanSpace ℝ (Fin k) => y) (Z21.intg hb continuous_id) s, h0, inner_zero_right]
    rw [this, Complex.ofReal_zero]
  have hsq : ∫ y, (inner ℝ y s : ℂ) ^ 2 ∂ν = ((∫ y, inner ℝ y s ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have key : charFun ν s - (1 - ((∫ y, inner ℝ y s ^ 2 ∂ν : ℝ) : ℂ) / 2) =
      ∫ y, (Complex.exp ((inner ℝ y s : ℂ) * Complex.I) -
        (1 + (inner ℝ y s : ℂ) * Complex.I - (inner ℝ y s : ℂ) ^ 2 / 2)) ∂ν := by
    rw [integral_sub i1 i2, charFun_apply]
    have ia : Integrable (fun y : EuclideanSpace ℝ (Fin k) => (1 : ℂ) + (inner ℝ y s : ℂ) * Complex.I) ν :=
      Z21.intg hb (by fun_prop)
    have ib : Integrable (fun y : EuclideanSpace ℝ (Fin k) => (inner ℝ y s : ℂ) ^ 2 / 2) ν :=
      Z21.intg hb (by fun_prop)
    have ic : Integrable (fun y : EuclideanSpace ℝ (Fin k) => (inner ℝ y s : ℂ) * Complex.I) ν :=
      Z21.intg hb (by fun_prop)
    rw [integral_sub ia ib, integral_add (integrable_const _) ic, integral_mul_const, hlin,
      integral_div, hsq]
    simp
  rw [key]
  refine (norm_integral_le_integral_norm _).trans ?_
  have : ∫ y, ‖Complex.exp ((inner ℝ y s : ℂ) * Complex.I) -
        (1 + (inner ℝ y s : ℂ) * Complex.I - (inner ℝ y s : ℂ) ^ 2 / 2)‖ ∂ν ≤
      ∫ y, a * ‖s‖ / 4 * inner ℝ y s ^ 2 ∂ν := by
    apply integral_mono_ae (i1.sub i2).norm (Z21.intg hb (by fun_prop))
    filter_upwards [hb] with y hy
    have h2 : |inner ℝ y s| ≤ a * ‖s‖ :=
      (abs_real_inner_le_norm y s).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    refine (cexp_taylor3 _ (h2.trans has)).trans ?_
    have e : |inner ℝ y s| ^ 3 = |inner ℝ y s| * inner ℝ y s ^ 2 := by
      rw [← sq_abs (inner ℝ y s)]; ring
    rw [e]
    have : 0 ≤ inner ℝ y s ^ 2 := sq_nonneg _
    nlinarith
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

lemma cf_norm {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) (s : EuclideanSpace ℝ (Fin k))
    (ha : 0 ≤ a) (has : a * ‖s‖ ≤ 1) :
    ‖charFun ν s‖ ≤ Real.exp (-(quadForm (covMat ν) s s) / 2 +
      a * ‖s‖ * quadForm (covMat ν) s s / 4) := by
  have h1 := cf_taylor hb h0 s ha has
  obtain ⟨hq0, hq1⟩ := covq_le hb h0 s
  set q := quadForm (covMat ν) s s
  have hq2 : q ≤ 1 := by
    have : a ^ 2 * ‖s‖ ^ 2 ≤ 1 := by
      have := mul_le_mul has has (by positivity) zero_le_one
      nlinarith
    linarith
  have hn : ‖(1 - (q : ℂ) / 2)‖ = 1 - q / 2 := by
    rw [show (1 - (q : ℂ) / 2) = ((1 - q / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h3 : ‖charFun ν s‖ ≤ 1 - q / 2 + a * ‖s‖ * q / 4 := by
    have := norm_sub_norm_le (charFun ν s) (1 - (q : ℂ) / 2)
    rw [hn] at this; linarith
  refine h3.trans ?_
  have := Real.add_one_le_exp (-q / 2 + a * ‖s‖ * q / 4)
  linarith

end Z41

end SZ41C


-- ===== Z41W =====
section SZ41W

open MeasureTheory ProbabilityTheory Complex

namespace Z41W

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- The character `y ↦ e^{i⟨y,u⟩}`. -/
noncomputable def ch (y u : E) : ℂ := Complex.exp (((inner ℝ y u : ℝ) : ℂ) * Complex.I)

lemma ch_cont : Continuous (fun p : E × E => ch p.1 p.2) := by
  unfold ch; fun_prop

lemma norm_ch (y u : E) : ‖ch y u‖ = 1 := by
  unfold ch; exact Complex.norm_exp_ofReal_mul_I _

lemma ch_add (y u v : E) : ch y (u + v) = ch y u * ch y v := by
  unfold ch; rw [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma ch_sub (y u v : E) : ch y (u - v) = ch y u * (starRingEnd ℂ) (ch y v) := by
  unfold ch
  rw [inner_sub_right, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma charFun_eq_ch (μ : Measure E) (t : E) : charFun μ t = ∫ y, ch y t ∂μ := rfl

lemma intg_bdd {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {f : α → ℂ} (hf : AEStronglyMeasurable f m) (h1 : ∀ x, ‖f x‖ ≤ 1) : Integrable f m :=
  Integrable.of_bound hf 1 (Filter.Eventually.of_forall h1)

/-- Positive-definiteness of characteristic functions, in the form used for the window argument. -/
lemma pd_ineq (μ : Measure E) [IsFiniteMeasure μ] (B : Set E) (hBf : volume B < ⊤) (δ : E) :
    ‖∫ p, charFun μ (p.1 + p.2 + δ) ∂((volume.restrict B).prod (volume.restrict B))‖ ≤
      ∫ y, ‖∫ u, ch y u ∂(volume.restrict B)‖ ^ 2 ∂μ ∧
    ∫ p, charFun μ (p.1 - p.2) ∂((volume.restrict B).prod (volume.restrict B)) =
      ((∫ y, ‖∫ u, ch y u ∂(volume.restrict B)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  haveI : IsFiniteMeasure (volume.restrict B : Measure E) := isFiniteMeasure_restrict.2 hBf.ne
  set νB : Measure E := volume.restrict B
  set h : E → ℂ := fun y => ∫ u, ch y u ∂νB with hh
  -- swap in the first integral
  have i1 : Integrable (Function.uncurry fun (p : E × E) (y : E) => ch y (p.1 + p.2 + δ))
      ((νB.prod νB).prod μ) := by
    refine intg_bdd ?_ (fun x => (norm_ch _ _).le)
    exact (ch_cont.comp (by fun_prop : Continuous fun x : (E × E) × E => (x.2, x.1.1 + x.1.2 + δ))).aestronglyMeasurable
  have i2 : Integrable (Function.uncurry fun (p : E × E) (y : E) => ch y (p.1 - p.2))
      ((νB.prod νB).prod μ) := by
    refine intg_bdd ?_ (fun x => (norm_ch _ _).le)
    exact (ch_cont.comp (by fun_prop : Continuous fun x : (E × E) × E => (x.2, x.1.1 - x.1.2))).aestronglyMeasurable
  have e1 : ∫ p, charFun μ (p.1 + p.2 + δ) ∂(νB.prod νB) = ∫ y, ch y δ * (h y * h y) ∂μ := by
    simp_rw [charFun_eq_ch]
    rw [integral_integral_swap i1]
    congr 1; funext y
    have : ∀ p : E × E, ch y (p.1 + p.2 + δ) = ch y δ * (ch y p.1 * ch y p.2) := by
      intro p; rw [ch_add, ch_add]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_prod_mul (fun u => ch y u) (fun v => ch y v)]
  have e2 : ∫ p, charFun μ (p.1 - p.2) ∂(νB.prod νB) = ∫ y, h y * (starRingEnd ℂ) (h y) ∂μ := by
    simp_rw [charFun_eq_ch]
    rw [integral_integral_swap i2]
    congr 1; funext y
    simp_rw [ch_sub]
    rw [integral_prod_mul (fun u => ch y u) (fun v => (starRingEnd ℂ) (ch y v)), integral_conj]
  have e3 : ∀ y, h y * (starRingEnd ℂ) (h y) = ((‖h y‖ ^ 2 : ℝ) : ℂ) := by
    intro y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · rw [e1]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext y
    rw [norm_mul, norm_ch, one_mul, norm_mul, sq]
  · rw [e2]
    simp_rw [e3]
    exact integral_ofReal

end Z41W

namespace Z41W

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

lemma integrable_exp_sq'' {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [show -(b : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

lemma geom (r : ℝ) (hr : 0 ≤ r) (u v δ : E) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (ht : 4 * r < ‖u + v + δ‖) : r ^ 2 + ‖δ‖ ^ 2 / 4 ≤ ‖u + v + δ‖ ^ 2 := by
  have h1 : ‖δ‖ ≤ ‖u + v + δ‖ + ‖u‖ + ‖v‖ := by
    have : δ = (u + v + δ) - u - v := by abel
    calc ‖δ‖ = ‖(u + v + δ) - u - v‖ := by rw [← this]
      _ ≤ ‖(u + v + δ) - u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖u + v + δ‖ + ‖u‖ + ‖v‖ := by linarith [norm_sub_le (u + v + δ) u]
  have h2 : r + ‖δ‖ / 2 ≤ ‖u + v + δ‖ := by linarith
  have h3 : 0 ≤ r + ‖δ‖ / 2 := by positivity
  nlinarith [mul_le_mul h2 h2 h3 (h3.trans h2), norm_nonneg δ]

theorem window (μ : Measure E) [IsFiniteMeasure μ] (Ψ : E → ℝ)
    (hΨ : ∀ t, charFun μ t = (Ψ t : ℂ)) (hΨ0 : ∀ t, 0 ≤ Ψ t)
    (B : Set E) {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 < γ) (hBm : MeasurableSet B)
    (hBr : ∀ u ∈ B, ‖u‖ ≤ r) (hB0 : 0 < volume.real B) (hBf : volume B < ⊤) :
    ∫ t, Set.indicator {t : E | 4 * r < ‖t‖} (fun t => Ψ t * Real.exp (-γ * ‖t‖ ^ 2)) t ≤
      (volume.real B)⁻¹ * Real.exp (-γ * r ^ 2) *
        (∫ t in Metric.closedBall (0 : E) (2 * r), Ψ t) *
        ∫ δ : E, Real.exp (-(γ / 4) * ‖δ‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict B : Measure E) := isFiniteMeasure_restrict.2 hBf.ne
  set νB : Measure E := volume.restrict B with hνB
  set vB := volume.real B with hvB
  set S : Set E := {t : E | 4 * r < ‖t‖} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  set f : E → ℝ := S.indicator (fun t => Ψ t * Real.exp (-γ * ‖t‖ ^ 2)) with hf
  -- basic facts on Ψ
  have hΨc : Continuous Ψ := by
    have : Ψ = fun t => (charFun μ t).re := by funext t; rw [hΨ]; simp
    rw [this]; exact Complex.continuous_re.comp continuous_charFun
  set Mμ := μ.real Set.univ
  have hΨb : ∀ t, Ψ t ≤ Mμ := by
    intro t
    have := norm_charFun_le (μ := μ) t
    rw [hΨ, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hfm : Measurable f :=
    (Measurable.mul hΨc.measurable (by fun_prop)).indicator hSm
  have hf0 : ∀ t, 0 ≤ f t := fun t => Set.indicator_nonneg (fun t _ => mul_nonneg (hΨ0 t)
    (Real.exp_pos _).le) t
  have hfle : ∀ t, f t ≤ Mμ * Real.exp (-γ * ‖t‖ ^ 2) := by
    intro t
    simp only [hf, Set.indicator]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hΨb t) (Real.exp_pos _).le
    · exact mul_nonneg ((hΨ0 t).trans (hΨb t)) (Real.exp_pos _).le
  have hfi : Integrable f := by
    refine ((integrable_exp_sq'' hγ).const_mul Mμ).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]; exact hfle t
  set F : E × E → E → ℝ := fun p δ => f (p.1 + p.2 + δ) with hF
  -- (1) translation invariance
  have hW1 : ∀ p : E × E, ∫ δ, F p δ = ∫ t, f t := by
    intro p; exact integral_add_left_eq_self f (p.1 + p.2)
  -- (2) integrability on the triple product
  have hFi : Integrable (Function.uncurry F) ((νB.prod νB).prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry F) ((νB.prod νB).prod volume) :=
      (hfm.comp (by fun_prop : Measurable fun x : (E × E) × E => x.1.1 + x.1.2 + x.2)).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨Filter.Eventually.of_forall fun p => hfi.comp_add_left (p.1 + p.2), ?_⟩
    have : (fun p : E × E => ∫ δ, ‖Function.uncurry F (p, δ)‖) = fun _ => ∫ t, f t := by
      funext p
      simp only [Function.uncurry_apply_pair, hF, Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      exact integral_add_left_eq_self f (p.1 + p.2)
    rw [this]; exact integrable_const _
  have hswap := integral_integral_swap hFi
  have hLHS : ∫ p, ∫ δ, F p δ ∂volume ∂(νB.prod νB) = vB * vB * ∫ t, f t := by
    simp_rw [hW1]
    rw [integral_const, smul_eq_mul]
    congr 1
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, hνB,
      Measure.restrict_apply_univ, hvB, measureReal_def]
  -- (3) pointwise bound for each δ
  have hae : ∀ᵐ p ∂(νB.prod νB), p.1 ∈ B ∧ p.2 ∈ B := by
    rw [hνB, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hBm.prod hBm)] with p hp
    exact hp
  have hPi : ∀ (g : E × E → E), Continuous g →
      Integrable (fun p => Ψ (g p)) (νB.prod νB) := by
    intro g hg
    refine Integrable.of_bound (hΨc.comp hg).aestronglyMeasurable Mμ
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΨ0 _)]; exact hΨb _
  have hW4 : ∀ δ : E, ∫ p, F p δ ∂(νB.prod νB) ≤
      Real.exp (-γ * (r ^ 2 + ‖δ‖ ^ 2 / 4)) * ∫ p, Ψ (p.1 + p.2 + δ) ∂(νB.prod νB) := by
    intro δ
    rw [← integral_const_mul]
    apply integral_mono_ae
    · refine Integrable.of_bound (hfm.comp (by fun_prop)).aestronglyMeasurable Mμ
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      exact (hfle _).trans (mul_le_of_le_one_right ((hΨ0 _).trans (hΨb 0))
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖p.1 + p.2 + δ‖])))
    · exact (hPi (fun p => p.1 + p.2 + δ) (by fun_prop)).const_mul _
    filter_upwards [hae] with p hp
    simp only [hF, hf, Set.indicator]
    split_ifs with hin
    · rw [mul_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (hΨ0 _)
      apply Real.exp_le_exp.2
      have := geom r hr p.1 p.2 δ (hBr _ hp.1) (hBr _ hp.2) hin
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (hΨ0 _)
  -- (4) positive definiteness
  set IΨ := ∫ t in Metric.closedBall (0 : E) (2 * r), Ψ t
  have hW5 : ∀ δ : E, ∫ p, Ψ (p.1 + p.2 + δ) ∂(νB.prod νB) ≤ ∫ p, Ψ (p.1 - p.2) ∂(νB.prod νB) := by
    intro δ
    obtain ⟨h1, h2⟩ := pd_ineq μ B hBf δ
    simp_rw [hΨ] at h1 h2
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [integral_complex_ofReal] at h2
    have h2' := Complex.ofReal_injective h2
    rw [h2']
    exact (le_abs_self _).trans h1
  have hW6 : ∫ p, Ψ (p.1 - p.2) ∂(νB.prod νB) ≤ vB * IΨ := by
    rw [integral_prod _ (hPi (fun p => p.1 - p.2) (by fun_prop))]
    have hIi : Integrable ((Metric.closedBall (0 : E) (2 * r)).indicator Ψ) := by
      refine (hΨc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have hin : ∀ u ∈ B, ∫ v, Ψ (u - v) ∂νB ≤ IΨ := by
      intro u hu
      have e1 : ∫ v, Ψ (u - v) ∂νB =
          ∫ v in B, (Metric.closedBall (0 : E) (2 * r)).indicator Ψ (u - v) := by
        rw [hνB]
        refine setIntegral_congr_fun hBm (fun v hv => ?_)
        rw [Set.indicator_of_mem]
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith [hBr u hu, hBr v hv]
      rw [e1]
      refine (setIntegral_le_integral (hIi.comp_sub_left u)
        (Filter.Eventually.of_forall fun v => Set.indicator_nonneg (fun t _ => hΨ0 t) _)).trans
        (le_of_eq ?_)
      rw [integral_sub_left_eq_self _ volume u, integral_indicator measurableSet_closedBall]
    calc ∫ u, ∫ v, Ψ ((u, v).1 - (u, v).2) ∂νB ∂νB ≤ ∫ _u, IΨ ∂νB := by
          apply integral_mono_ae
          · exact (hPi (fun p => p.1 - p.2) (by fun_prop)).integral_prod_left
          · exact integrable_const _
          rw [hνB]
          filter_upwards [ae_restrict_mem hBm] with u hu
          exact hin u hu
      _ = vB * IΨ := by
          rw [integral_const, smul_eq_mul, measureReal_def, hνB, Measure.restrict_apply_univ, hvB,
            measureReal_def]
  -- (5) assemble
  have hIΨ0 : 0 ≤ IΨ := setIntegral_nonneg measurableSet_closedBall (fun t _ => hΨ0 t)
  have hG : ∫ δ : E, ∫ p, F p δ ∂(νB.prod νB) ≤
      ∫ δ : E, vB * IΨ * Real.exp (-γ * r ^ 2) * Real.exp (-(γ / 4) * ‖δ‖ ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun δ => integral_nonneg fun p => hf0 _
    · exact (integrable_exp_sq'' (by positivity : 0 < γ / 4)).const_mul _
    · refine Filter.Eventually.of_forall fun δ => (hW4 δ).trans ?_
      have h5 := (hW5 δ).trans hW6
      have e : Real.exp (-γ * (r ^ 2 + ‖δ‖ ^ 2 / 4)) =
          Real.exp (-γ * r ^ 2) * Real.exp (-(γ / 4) * ‖δ‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h5
        (mul_nonneg (Real.exp_pos (-γ * r ^ 2)).le (Real.exp_pos (-(γ / 4) * ‖δ‖ ^ 2)).le)
      linarith
  rw [← hswap, hLHS, integral_const_mul] at hG
  have hvB2 : 0 < vB * vB := mul_pos hB0 hB0
  rw [show (vB)⁻¹ * Real.exp (-γ * r ^ 2) * IΨ * ∫ δ : E, Real.exp (-(γ / 4) * ‖δ‖ ^ 2) =
    (vB * IΨ * Real.exp (-γ * r ^ 2) * ∫ δ : E, Real.exp (-(γ / 4) * ‖δ‖ ^ 2)) / (vB * vB) by
      field_simp]
  rw [le_div_iff₀ hvB2]
  linarith [hG]

end Z41W

end SZ41W


-- ===== Z41S =====
section SZ41S

open MeasureTheory ProbabilityTheory Complex

namespace Z41S

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `m`-fold convolution power. -/
noncomputable def cpow (σ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | m + 1 => cpow σ m ∗ σ

instance cpow_prob (σ : Measure E) [IsProbabilityMeasure σ] (m : ℕ) :
    IsProbabilityMeasure (cpow σ m) := by
  induction m with
  | zero => simp only [cpow]; infer_instance
  | succ m ih => simp only [cpow]; infer_instance

lemma charFun_cpow (σ : Measure E) [IsProbabilityMeasure σ] (m : ℕ) (t : E) :
    charFun (cpow σ m) t = charFun σ t ^ m := by
  induction m with
  | zero => simp [cpow, charFun_dirac]
  | succ m ih => simp only [cpow]; rw [charFun_conv, ih, pow_succ]

/-- The symmetrised, rescaled, Gaussian-smoothed measure. -/
noncomputable def symMeas (ν : Measure E) (m : ℕ) (c b : ℝ) : Measure E :=
  ((cpow (ν ∗ ν.map ((-1 : ℝ) • ·)) m).map (c • ·)) ∗ (stdGaussian E).map (b • ·)

lemma symMeas_prob (ν : Measure E) [IsProbabilityMeasure ν] (m : ℕ) (c b : ℝ) :
    IsProbabilityMeasure (symMeas ν m c b) := by
  unfold symMeas
  haveI : IsProbabilityMeasure (ν.map ((-1 : ℝ) • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure ((cpow (ν ∗ ν.map ((-1 : ℝ) • ·)) m).map (c • ·)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure ((stdGaussian E).map (b • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  infer_instance

lemma charFun_symMeas (ν : Measure E) [IsProbabilityMeasure ν] (m : ℕ) (c b : ℝ) (t : E) :
    charFun (symMeas ν m c b) t =
      (((‖charFun ν (c • t)‖ ^ 2) ^ m * Real.exp (-(b ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure (ν.map ((-1 : ℝ) • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure ((cpow (ν ∗ ν.map ((-1 : ℝ) • ·)) m).map (c • ·)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure ((stdGaussian E).map (b • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  unfold symMeas
  rw [charFun_conv, charFun_map_smul, charFun_cpow, charFun_conv, charFun_map_smul,
    charFun_map_smul, charFun_stdGaussian]
  have e1 : charFun ν ((-1 : ℝ) • c • t) = (starRingEnd ℂ) (charFun ν (c • t)) := by
    rw [neg_one_smul, charFun_neg]
  rw [e1, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_smul, Real.norm_eq_abs]
  push_cast
  congr 3
  rw [mul_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast; ring

end Z41S

end SZ41S


-- ===== Z41E =====
section SZ41E

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma qf_smul_mat {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm (c • D) u u = c * quadForm D u u := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Gaussian integral `∫ exp(-c tᵀDt) dt`. -/
lemma gint {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef) {c : ℝ} (hc : 0 < c) :
    ∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-c * quadForm D t t) =
      (2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * c) ^ k * D.det)) := by
  have hD' : ((2 * c) • D).PosDef := hD.smul (by positivity)
  have h := UniformKIV.gaussDens_fourier hD' 0
  simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    qf_smul_mat] at h
  rw [integral_complex_ofReal] at h
  have e1 : gaussDens ((2 * c) • D) 0 = 1 / Real.sqrt ((2 * Real.pi) ^ k * ((2 * c) ^ k * D.det)) := by
    unfold gaussDens quadForm
    simp [Matrix.det_smul, Fintype.card_fin]
  rw [e1] at h
  have e2 : (fun t : EuclideanSpace ℝ (Fin k) => Real.exp (-(2 * c * quadForm D t t) / 2)) =
      fun t => Real.exp (-c * quadForm D t t) := by
    funext t; congr 1; ring
  rw [e2] at h
  have h2 : (2 * Real.pi) ^ k ≠ 0 := by positivity
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul] at h
  have h4 := Complex.ofReal_injective h
  rw [div_eq_mul_inv, mul_comm]
  field_simp at h4 ⊢
  linarith

lemma pd_of_lower {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hs : D.IsSymm) {s : ℝ} (hs0 : 0 < s)
    (hD : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm D u u) : D.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · show Dᴴ = D
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · have h1 := hD (WithLp.toLp 2 x)
    have h3 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ := by
      rw [norm_pos_iff]; intro h; apply hx
      have := congrArg WithLp.ofLp h; simpa using this
    have h2 : quadForm D (WithLp.toLp 2 x) (WithLp.toLp 2 x) = star x ⬝ᵥ (D *ᵥ x) := by
      simp [quadForm]
    have : 0 < s * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
    linarith

/-- The cube of half side `ρ`. -/
def cube (k : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun _ => Set.Icc (-ρ) ρ)

lemma cube_meas (k : ℕ) (ρ : ℝ) : MeasurableSet (cube k ρ) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (by fun_prop)

lemma cube_vol (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : volume (cube k ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := by
  unfold cube
  rw [(PiLp.volume_preserving_ofLp (ι := Fin k)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

lemma cube_norm (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin k)) (hu : u ∈ cube k ρ) :
    ‖u‖ ≤ Real.sqrt k * ρ := by
  rw [EuclideanSpace.norm_eq]
  rw [show Real.sqrt k * ρ = Real.sqrt (k * ρ ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]]
  apply Real.sqrt_le_sqrt
  have : ∀ i, ‖u i‖ ^ 2 ≤ ρ ^ 2 := by
    intro i
    have hi := hu i (Set.mem_univ _)
    rw [Real.norm_eq_abs, sq_abs]
    simp only [Set.mem_Icc] at hi
    nlinarith
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin k, ρ ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = k * ρ ^ 2 := by simp

end Z41

namespace Z41

lemma exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith) (n := 1) (by norm_num)
  simp at h
  rw [abs_le] at h
  rw [abs_of_nonneg h0] at h
  linarith [h.2]

lemma ysqrt {y : ℝ} (hy : 0 ≤ y) : y * Real.sqrt y ≤ Real.exp y := by
  have h1 : Real.sqrt y ≤ (1 + y) / 2 := by
    nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y, sq_nonneg (Real.sqrt y - 1)]
  have h2 := Real.quadratic_le_exp_of_nonneg hy
  nlinarith [mul_le_mul_of_nonneg_left h1 hy]

lemma P32 {P kR : ℝ} (hP : 0 ≤ P) (hk : 0 < kR) :
    P * Real.sqrt P ≤ 8 * kR * Real.sqrt kR * Real.exp (P / (4 * kR)) := by
  set y := P / (4 * kR) with hy
  have hy0 : 0 ≤ y := by positivity
  have hPy : P = 4 * kR * y := by rw [hy]; field_simp
  have hsq : Real.sqrt P = 2 * Real.sqrt kR * Real.sqrt y := by
    rw [hPy, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq, hPy]
  have := ysqrt hy0
  have hk' : 0 ≤ kR * Real.sqrt kR := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hk']

/-- Arithmetic core of the estimate near the origin. -/
lemma regA {n : ℕ} (hn : 1 ≤ n) {kR τ σ0 N q b2 dzw Δ : ℝ} (hk : 1 ≤ kR) (hτ : 0 < τ) (hσ : 0 < σ0)
    (hN : 0 ≤ N) (hq : 0 ≤ q) (hb2 : 0 ≤ b2)
    (hP : σ0 ^ 2 * N ^ 2 ≤ n * q + b2 * N ^ 2) (hqT : q ≤ (τ * N) ^ 2)
    (hT : τ * N ≤ 1 / (4 * kR)) (hdzw : dzw ≤ τ * N * q / 2)
    (hΔ : Δ ≤ n * dzw * Real.exp (-q / 2 + τ * N * q / 4) ^ (n - 1) * Real.exp (-(b2 * N ^ 2) / 2)) :
    Δ ≤ 5 * (τ * kR * Real.sqrt kR / σ0) *
      Real.exp (-(1 / 2 - 5 / (16 * kR)) * (n * q + b2 * N ^ 2)) := by
  obtain ⟨P, hPdef⟩ : ∃ P, n * q + b2 * N ^ 2 = P := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, τ * N = T := ⟨_, rfl⟩
  rw [hPdef] at hP ⊢
  rw [hTdef] at hqT hT hdzw hΔ
  have hk0 : 0 < kR := by linarith
  have hT0 : 0 ≤ T := by rw [← hTdef]; positivity
  have hT1 : T ≤ 1 / 4 := by
    refine hT.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQP : n * q ≤ P := by rw [← hPdef]; nlinarith [sq_nonneg N]
  have hP0 : 0 ≤ P := le_trans (by positivity) hQP
  -- exponent bound
  have hpow : Real.exp (-q / 2 + T * q / 4) ^ (n - 1) * Real.exp (-(b2 * N ^ 2) / 2) ≤
      Real.exp (1 / 32 + P / (16 * kR) - P / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
    rw [hc]
    have h1 : q / 2 ≤ 1 / 32 := by nlinarith
    have h2 : (n - 1) * (T * q / 4) ≤ n * q * T / 4 := by nlinarith
    have h3 : n * q * T / 4 ≤ P / (16 * kR) := by
      have : T ≤ 1 / (4 * kR) := hT
      have : n * q * T ≤ P * (1 / (4 * kR)) := mul_le_mul hQP this hT0 hP0
      have e : P * (1 / (4 * kR)) / 4 = P / (16 * kR) := by field_simp; ring
      linarith
    have hb : b2 * N ^ 2 = P - n * q := by rw [← hPdef]; ring
    rw [hb]
    nlinarith
  -- T * Q ≤ τ P √P / σ0
  have hNle : N ≤ Real.sqrt P / σ0 := by
    rw [le_div_iff₀ hσ]
    rw [show N * σ0 = Real.sqrt ((σ0 * N) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hTQ : T * (n * q) ≤ τ * (P * Real.sqrt P) / σ0 := by
    have : T * (n * q) ≤ T * P := mul_le_mul_of_nonneg_left hQP hT0
    have h2 : T * P ≤ τ * (Real.sqrt P / σ0) * P := by
      rw [← hTdef]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNle hτ.le) hP0
    have e : τ * (Real.sqrt P / σ0) * P = τ * (P * Real.sqrt P) / σ0 := by ring
    linarith
  have hP32 := P32 hP0 hk0
  have hmain : n * dzw ≤ 4 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (P / (4 * kR)) := by
    have h1 : n * dzw ≤ T * (n * q) / 2 := by nlinarith
    have h2 : τ * (P * Real.sqrt P) / σ0 ≤ τ * (8 * kR * Real.sqrt kR * Real.exp (P / (4 * kR))) / σ0 := by
      apply div_le_div_of_nonneg_right _ hσ.le
      exact mul_le_mul_of_nonneg_left hP32 hτ.le
    have e : τ * (8 * kR * Real.sqrt kR * Real.exp (P / (4 * kR))) / σ0 / 2 =
        4 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (P / (4 * kR)) := by ring
    linarith
  have hdzw0 : 0 ≤ n * dzw ∨ n * dzw < 0 := le_or_gt 0 _
  have hE : Real.exp (P / (4 * kR)) * Real.exp (1 / 32 + P / (16 * kR) - P / 2) ≤
      5 / 4 * Real.exp (-(1 / 2 - 5 / (16 * kR)) * P) := by
    rw [← Real.exp_add]
    have e : P / (4 * kR) + (1 / 32 + P / (16 * kR) - P / 2) = 1 / 32 + (-(1 / 2 - 5 / (16 * kR)) * P) := by
      field_simp; ring
    rw [e, Real.exp_add]
    have := exp_small (x := 1 / 32) (by norm_num) (by norm_num)
    have hpos := Real.exp_pos (-(1 / 2 - 5 / (16 * kR)) * P)
    nlinarith
  have hA0 : 0 ≤ τ * kR * Real.sqrt kR / σ0 := by positivity
  have hexp0 : 0 ≤ Real.exp (-q / 2 + T * q / 4) ^ (n - 1) * Real.exp (-(b2 * N ^ 2) / 2) := by
    positivity
  rcases hdzw0 with h0 | h0
  · calc Δ ≤ n * dzw * (Real.exp (-q / 2 + T * q / 4) ^ (n - 1) * Real.exp (-(b2 * N ^ 2) / 2)) := by
          rw [← mul_assoc]; exact hΔ
      _ ≤ (4 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (P / (4 * kR))) *
          Real.exp (1 / 32 + P / (16 * kR) - P / 2) := mul_le_mul hmain hpow hexp0 (by positivity)
      _ = 4 * (τ * kR * Real.sqrt kR / σ0) * (Real.exp (P / (4 * kR)) *
          Real.exp (1 / 32 + P / (16 * kR) - P / 2)) := by ring
      _ ≤ 4 * (τ * kR * Real.sqrt kR / σ0) * (5 / 4 * Real.exp (-(1 / 2 - 5 / (16 * kR)) * P)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 5 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (-(1 / 2 - 5 / (16 * kR)) * P) := by ring
  · have : n * dzw * (Real.exp (-q / 2 + T * q / 4) ^ (n - 1) * Real.exp (-(b2 * N ^ 2) / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0.le hexp0
    have : 0 ≤ 5 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (-(1 / 2 - 5 / (16 * kR)) * P) := by
      positivity
    nlinarith

end Z41

namespace Z41

lemma pw_mid {n : ℕ} {q b2 N T R2 P : ℝ} {z : ℂ} (hq0 : 0 ≤ q) (hb : 0 ≤ R2) (hR : R2 ≤ b2 * N ^ 2)
    (hPd : (n : ℝ) * q + b2 * N ^ 2 = P) (hT : T ≤ 1 / 2)
    (hz : ‖z‖ ≤ Real.exp (-q / 2 + T * q / 4)) :
    ‖z‖ ^ n * Real.exp (-(b2 * N ^ 2) / 2) ≤ Real.exp (-R2 / 8) * Real.exp (-P / 8) := by
  have hQ0 : 0 ≤ (n : ℝ) * q := by positivity
  have hz' : ‖z‖ ^ n ≤ Real.exp ((n : ℝ) * (-q / 2 + T * q / 4)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hz n
  have h1 : T * q ≤ 1 / 2 * q := mul_le_mul_of_nonneg_right hT hq0
  have h2 : (n : ℝ) * (T * q / 4) ≤ n * (q / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : (n : ℝ) * (-q / 2 + T * q / 4) = -((n : ℝ) * q) / 2 + n * (T * q / 4) := by ring
  have e2 : (n : ℝ) * (q / 8) = (n * q) / 8 := by ring
  calc ‖z‖ ^ n * Real.exp (-(b2 * N ^ 2) / 2) ≤
        Real.exp ((n : ℝ) * (-q / 2 + T * q / 4)) * Real.exp (-(b2 * N ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hz' (Real.exp_pos _).le
    _ ≤ Real.exp (-R2 / 8) * Real.exp (-P / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2
        rw [e1]; linarith

lemma pw_n1 {q b2 N τ R2 P : ℝ} {z : ℂ} (hb : 0 ≤ R2) (hR : R2 ≤ b2 * N ^ 2)
    (hPd : q + b2 * N ^ 2 = P) (hqT : q ≤ (τ * N) ^ 2) (hτb : τ ^ 2 ≤ b2) (hz1 : ‖z‖ ≤ 1) :
    ‖z‖ * Real.exp (-(b2 * N ^ 2) / 2) ≤ Real.exp (-R2 / 8) * Real.exp (-P / 8) := by
  have h1 : q ≤ τ ^ 2 * N ^ 2 := by rw [← mul_pow]; exact hqT
  have h2 : τ ^ 2 * N ^ 2 ≤ b2 * N ^ 2 := mul_le_mul_of_nonneg_right hτb (sq_nonneg N)
  calc ‖z‖ * Real.exp (-(b2 * N ^ 2) / 2) ≤ 1 * Real.exp (-(b2 * N ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hz1 (Real.exp_pos _).le
    _ ≤ _ := by
        rw [one_mul, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith

lemma pw_far {n : ℕ} {b2 N : ℝ} {z : ℂ} (hz1 : ‖z‖ ≤ 1) :
    ‖z‖ ^ n * Real.exp (-(b2 * N ^ 2) / 2) ≤
      (‖z‖ ^ 2) ^ (n / 2) * Real.exp (-(b2 * N ^ 2) / 4) * Real.exp (-(b2 * N ^ 2) / 4) := by
  have hzz : ‖z‖ ^ n ≤ (‖z‖ ^ 2) ^ (n / 2) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega)
  rw [mul_assoc, ← Real.exp_add, show -(b2 * N ^ 2) / 4 + -(b2 * N ^ 2) / 4 =
    -(b2 * N ^ 2) / 2 by ring]
  exact mul_le_mul_of_nonneg_right hzz (Real.exp_pos _).le

lemma pw_gauss {R2 P bN : ℝ} (hb : 0 ≤ R2) (hR : R2 ≤ bN) (hP : bN ≤ P) :
    Real.exp (-P / 2) ≤ Real.exp (-R2 / 8) * Real.exp (-P / 8) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith

lemma pw_A {n : ℕ} (hn : 1 ≤ n) {kR τ σ0 N q b2 : ℝ} (z : ℂ) (hk : 1 ≤ kR) (hτ : 0 < τ)
    (hσ : 0 < σ0) (hN : 0 ≤ N) (hq0 : 0 ≤ q) (hqT : q ≤ (τ * N) ^ 2) (hb2 : 0 ≤ b2)
    (hP : σ0 ^ 2 * N ^ 2 ≤ n * q + b2 * N ^ 2)
    (hzt : τ * N ≤ 1 → ‖z - (1 - (q : ℂ) / 2)‖ ≤ τ * N * q / 4)
    (hzn : τ * N ≤ 1 → ‖z‖ ≤ Real.exp (-q / 2 + τ * N * q / 4)) (hA : τ * N ≤ 1 / (4 * kR)) :
    ‖z ^ n - ((Real.exp (-q / 2) : ℝ) : ℂ) ^ n‖ * Real.exp (-(b2 * N ^ 2) / 2) ≤
      5 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (-(1 / 2 - 5 / (16 * kR)) * (n * q + b2 * N ^ 2)) := by
  have hk0 : 0 < kR := by linarith
  have hT0 : 0 ≤ τ * N := by positivity
  have hT1 : τ * N ≤ 1 := hA.trans (by rw [div_le_one (by positivity)]; linarith)
  have hT4 : τ * N ≤ 1 / 4 := hA.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, ((Real.exp (-q / 2) : ℝ) : ℂ) = w := ⟨_, rfl⟩
  rw [hw]
  have hwn : ‖w‖ = Real.exp (-q / 2) := by
    rw [← hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hwM : ‖w‖ ≤ Real.exp (-q / 2 + τ * N * q / 4) := by
    rw [hwn]; apply Real.exp_le_exp.2
    have : 0 ≤ τ * N * q / 4 := by positivity
    linarith
  have hzw : ‖z - w‖ ≤ τ * N * q / 2 := by
    have h1 := hzt hT1
    have h2 : ‖(1 - (q : ℂ) / 2) - w‖ ≤ 3 / 16 * q ^ 2 := by
      rw [← hw, show (1 - (q : ℂ) / 2) - ((Real.exp (-q / 2) : ℝ) : ℂ) =
        (((1 - q / 2) - Real.exp (-q / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      exact exp_quad hq0 (by nlinarith)
    have h3 : q ^ 2 ≤ τ * N * q := by
      have : q ≤ τ * N := hqT.trans (by nlinarith)
      nlinarith
    calc ‖z - w‖ = ‖(z - (1 - (q : ℂ) / 2)) + ((1 - (q : ℂ) / 2) - w)‖ := by ring_nf
      _ ≤ ‖z - (1 - (q : ℂ) / 2)‖ + ‖(1 - (q : ℂ) / 2) - w‖ := norm_add_le _ _
      _ ≤ τ * N * q / 2 := by nlinarith
  have hpd := pow_diff z w (hzn hT1) hwM n
  exact regA hn hk hτ hσ hN hq0 hb2 hP hqT hA hzw
    (mul_le_mul_of_nonneg_right hpd (Real.exp_pos _).le)

lemma pw_core {n : ℕ} (hn : 1 ≤ n) {kR τ σ0 N q b2 : ℝ} (z : ℂ) (hk : 1 ≤ kR) (hτ : 0 < τ)
    (hσ : 0 < σ0) (hN : 0 ≤ N) (hq0 : 0 ≤ q) (hqT : q ≤ (τ * N) ^ 2) (hb2 : 0 ≤ b2)
    (hτb : τ ^ 2 ≤ b2) (hP : σ0 ^ 2 * N ^ 2 ≤ n * q + b2 * N ^ 2) (hz1 : ‖z‖ ≤ 1)
    (hzt : τ * N ≤ 1 → ‖z - (1 - (q : ℂ) / 2)‖ ≤ τ * N * q / 4)
    (hzn : τ * N ≤ 1 → ‖z‖ ≤ Real.exp (-q / 2 + τ * N * q / 4)) :
    ‖z ^ n - ((Real.exp (-q / 2) : ℝ) : ℂ) ^ n‖ * Real.exp (-(b2 * N ^ 2) / 2) ≤
      5 * (τ * kR * Real.sqrt kR / σ0) * Real.exp (-(1 / 2 - 5 / (16 * kR)) * (n * q + b2 * N ^ 2)) +
      2 * Real.exp (-(b2 * (1 / (4 * kR * τ)) ^ 2) / 8) * Real.exp (-(n * q + b2 * N ^ 2) / 8) +
      (if 2 ≤ n ∧ 1 / (2 * τ) < N then
        (‖z‖ ^ 2) ^ (n / 2) * Real.exp (-(b2 * N ^ 2) / 4) * Real.exp (-(b2 * N ^ 2) / 4) else 0) := by
  have hk0 : 0 < kR := by linarith
  have hA1 : 0 ≤ 5 * (τ * kR * Real.sqrt kR / σ0) *
      Real.exp (-(1 / 2 - 5 / (16 * kR)) * (n * q + b2 * N ^ 2)) := by positivity
  have hA2 : 0 ≤ 2 * Real.exp (-(b2 * (1 / (4 * kR * τ)) ^ 2) / 8) *
      Real.exp (-(n * q + b2 * N ^ 2) / 8) := by positivity
  have hA3 : 0 ≤ (if 2 ≤ n ∧ 1 / (2 * τ) < N then
        (‖z‖ ^ 2) ^ (n / 2) * Real.exp (-(b2 * N ^ 2) / 4) * Real.exp (-(b2 * N ^ 2) / 4) else 0) := by
    split_ifs <;> positivity
  by_cases hA : τ * N ≤ 1 / (4 * kR)
  · have := pw_A hn z hk hτ hσ hN hq0 hqT hb2 hP hzt hzn hA
    linarith
  · have hA' : 1 / (4 * kR) < τ * N := lt_of_not_ge hA
    have hR1 : 1 / (4 * kR * τ) < N := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < 4 * kR)).1 hA'
      linarith
    have hR0 : 0 ≤ b2 * (1 / (4 * kR * τ)) ^ 2 := by positivity
    have hNR : b2 * (1 / (4 * kR * τ)) ^ 2 ≤ b2 * N ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hb2
      have : 0 ≤ 1 / (4 * kR * τ) := by positivity
      nlinarith
    have hQ0 : 0 ≤ (n : ℝ) * q := by positivity
    have hwn : ‖((Real.exp (-q / 2) : ℝ) : ℂ)‖ ^ n * Real.exp (-(b2 * N ^ 2) / 2) =
        Real.exp (-(n * q + b2 * N ^ 2) / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1; ring
    have hsplit : ‖z ^ n - ((Real.exp (-q / 2) : ℝ) : ℂ) ^ n‖ * Real.exp (-(b2 * N ^ 2) / 2) ≤
        ‖z‖ ^ n * Real.exp (-(b2 * N ^ 2) / 2) + Real.exp (-(n * q + b2 * N ^ 2) / 2) := by
      have h1 : ‖z ^ n - ((Real.exp (-q / 2) : ℝ) : ℂ) ^ n‖ ≤
          ‖z‖ ^ n + ‖((Real.exp (-q / 2) : ℝ) : ℂ)‖ ^ n := by
        rw [← norm_pow, ← norm_pow]; exact norm_sub_le _ _
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b2 * N ^ 2) / 2)).le
      rw [add_mul, hwn] at this
      exact this
    have hg := pw_gauss (P := (n : ℝ) * q + b2 * N ^ 2) hR0 hNR (by linarith)
    by_cases hn1 : n = 1
    · subst hn1
      have := pw_n1 (P := ((1 : ℕ) : ℝ) * q + b2 * N ^ 2) hR0 hNR (by push_cast; ring) hqT hτb hz1
      simp only [pow_one] at hsplit ⊢
      linarith
    · have hn2 : 2 ≤ n := by omega
      by_cases hB : τ * N ≤ 1 / 2
      · have := pw_mid (P := (n : ℝ) * q + b2 * N ^ 2) hq0 hR0 hNR rfl hB (hzn (by linarith))
        linarith
      · have hB' : 1 / 2 < τ * N := lt_of_not_ge hB
        have hfar : 1 / (2 * τ) < N := by
          have h2t : (0 : ℝ) < 2 * τ := by linarith
          rw [div_lt_iff₀ h2t]; linarith
        rw [if_pos (show 2 ≤ n ∧ 1 / (2 * τ) < N from ⟨hn2, hfar⟩)]
        have := pw_far (n := n) (b2 := b2) (N := N) hz1
        linarith

end Z41

end SZ41E


-- ===== Z41F =====
section SZ41F

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma norm_cexp_neg {k : ℕ} (t x : EuclideanSpace ℝ (Fin k)) :
    ‖Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [show -((inner ℝ t x : ℝ) : ℂ) * Complex.I = ((-(inner ℝ t x) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma integrable_f1 {k : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n *
        ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ)) := by
  have hb2 : 0 < β ^ 2 / 2 := by positivity
  have hcf : Continuous (fun t : EuclideanSpace ℝ (Fin k) => charFun ν ((Real.sqrt n)⁻¹ • t)) :=
    (continuous_charFun (μ := ν)).comp (continuous_const_smul _)
  have hc : Continuous (fun t : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n *
        ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ)) := by
    fun_prop
  refine ((integrable_exp_sq' (k := k) hb2)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_mul, norm_cexp_neg, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc ‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ n * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) ≤
        1 * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
          (Real.exp_pos _).le
    _ = Real.exp (-(β ^ 2 / 2) * ‖t‖ ^ 2) := by rw [one_mul]; congr 1; ring

lemma integrable_f2 {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) {σ0 : ℝ} (hσ0 : 0 < σ0)
    (hσ : ∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm D u u)
    (x : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * ((Real.exp (-quadForm D t t / 2) : ℝ) : ℂ)) := by
  have hs : 0 < σ0 ^ 2 / 2 := by positivity
  have hq : Continuous (fun t : EuclideanSpace ℝ (Fin k) => quadForm D t t) := by
    unfold quadForm; fun_prop
  have hc : Continuous (fun t : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * ((Real.exp (-quadForm D t t / 2) : ℝ) : ℂ)) := by
    fun_prop
  refine ((integrable_exp_sq' (k := k) hs)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_cexp_neg, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have := hσ t
  linarith

/-- Fourier bound for `|p(x) - q(x)|`. -/
lemma rep_bound {k : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ : β ≠ 0) {σ0 : ℝ} (hσ0 : 0 < σ0)
    (hσ : ∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u)
    (x : EuclideanSpace ℝ (Fin k)) :
    |smoothDensity n ν β x - gaussDens (smoothCov ν β) x| ≤
      ((2 * Real.pi) ^ k)⁻¹ * ∫ t : EuclideanSpace ℝ (Fin k),
        ‖(charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n * ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
          ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ)‖ := by
  have hPD : (smoothCov ν β).PosDef := pd_of_lower (Z61.smoothCov_isSymm ν β) (by positivity) hσ
  have h1 := p_fourier n ν hβ x
  have h2 := UniformKIV.gaussDens_fourier hPD x
  have i1 := integrable_f1 n ν hβ x
  have i2 := integrable_f2 (smoothCov ν β) hσ0 hσ x
  have hdiff := congrArg₂ (· - ·) h1 h2

  rw [← mul_sub, ← integral_sub i1 i2, ← Complex.ofReal_sub] at hdiff
  have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
    (fun t : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) * (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n *
        ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ))
  have e : (fun t : EuclideanSpace ℝ (Fin k) => ‖Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
        (charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n * ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
      Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ)‖) = fun t =>
      ‖(charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n * ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
          ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ)‖ := by
    funext t
    rw [mul_assoc, ← mul_sub, norm_mul, norm_cexp_neg, one_mul]
  rw [e] at hnorm
  have hc : ‖((((2 * Real.pi) ^ k : ℝ) : ℂ))⁻¹‖ = ((2 * Real.pi) ^ k)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := congrArg norm hdiff
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, hc] at this
  rw [this]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end Z41

namespace Z41

lemma qf_smul_vec {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm M (c • u) (c • u) = c ^ 2 * quadForm M u u := by
  unfold quadForm
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma P_split {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : EuclideanSpace ℝ (Fin k)) :
    quadForm (smoothCov ν β) t t =
      n * quadForm (covMat ν) ((Real.sqrt n)⁻¹ • t) ((Real.sqrt n)⁻¹ • t) + β ^ 2 * ‖t‖ ^ 2 := by
  unfold smoothCov
  rw [Z61.qf_add_smul_one, qf_smul_vec, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma pointwise {k : ℕ} (hk : 1 ≤ k) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) {n : ℕ} (hn : 1 ≤ n)
    {β σ0 : ℝ} (hσ0 : 0 < σ0) (hτb : (a / Real.sqrt n) ^ 2 ≤ β ^ 2)
    (hσ : ∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u)
    (t : EuclideanSpace ℝ (Fin k)) :
    ‖(charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n * ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
        ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ)‖ ≤
      5 * ((a / Real.sqrt n) * k * Real.sqrt k / σ0) *
        Real.exp (-(1 / 2 - 5 / (16 * k)) * quadForm (smoothCov ν β) t t) +
      2 * Real.exp (-(β ^ 2 * (1 / (4 * k * (a / Real.sqrt n))) ^ 2) / 8) *
        Real.exp (-quadForm (smoothCov ν β) t t / 8) +
      (if 2 ≤ n ∧ 1 / (2 * (a / Real.sqrt n)) < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0) := by
  have hnR : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnR
  have hs : ‖(Real.sqrt n)⁻¹ • t‖ = (Real.sqrt n)⁻¹ * ‖t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnR)]
  have haS : a * ‖(Real.sqrt n)⁻¹ • t‖ = (a / Real.sqrt n) * ‖t‖ := by rw [hs]; ring
  obtain ⟨hq0, hq1⟩ := covq_le hb h0 ((Real.sqrt n)⁻¹ • t)
  rw [P_split ν β hn t]
  have he2 : ((Real.exp (-(n * quadForm (covMat ν) ((Real.sqrt n)⁻¹ • t) ((Real.sqrt n)⁻¹ • t) +
      β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) =
      ((Real.exp (-quadForm (covMat ν) ((Real.sqrt n)⁻¹ • t) ((Real.sqrt n)⁻¹ • t) / 2) : ℝ) : ℂ) ^ n *
        ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [he2, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hP := hσ t
  rw [P_split ν β hn t] at hP
  have := pw_core (n := n) hn (kR := k) (τ := a / Real.sqrt n) (σ0 := σ0) (N := ‖t‖)
    (q := quadForm (covMat ν) ((Real.sqrt n)⁻¹ • t) ((Real.sqrt n)⁻¹ • t)) (b2 := β ^ 2)
    (charFun ν ((Real.sqrt n)⁻¹ • t)) (by exact_mod_cast hk) hτ hσ0 (norm_nonneg _) hq0
    (by rw [← haS, mul_pow]; exact hq1) (sq_nonneg _) hτb hP (norm_charFun_le_one _)
    (fun h => by
      have := cf_taylor hb h0 ((Real.sqrt n)⁻¹ • t) ha.le (by rw [haS]; exact h)
      rw [haS] at this; exact this)
    (fun h => by
      have := cf_norm hb h0 ((Real.sqrt n)⁻¹ • t) ha.le (by rw [haS]; exact h)
      rw [haS] at this; exact this)
  exact this

end Z41

namespace Z41

lemma psi_small {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) {n : ℕ} (hn : 2 ≤ n)
    (β : ℝ) (t : EuclideanSpace ℝ (Fin k)) (ht : ‖t‖ ≤ 1 / (4 * (a / Real.sqrt n))) :
    (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) ≤
      Real.exp (-(1 / 4) * quadForm (smoothCov ν β) t t) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnR
  have hs : ‖(Real.sqrt n)⁻¹ • t‖ = (Real.sqrt n)⁻¹ * ‖t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnR)]
  have haS : a * ‖(Real.sqrt n)⁻¹ • t‖ = (a / Real.sqrt n) * ‖t‖ := by rw [hs]; ring
  have hT : (a / Real.sqrt n) * ‖t‖ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left ht hτ.le
    rw [show a / Real.sqrt n * (1 / (4 * (a / Real.sqrt n))) = 1 / 4 by field_simp] at this
    exact this
  obtain ⟨hq0, _⟩ := covq_le hb h0 ((Real.sqrt n)⁻¹ • t)
  set q := quadForm (covMat ν) ((Real.sqrt n)⁻¹ • t) ((Real.sqrt n)⁻¹ • t) with hqdef
  have hz := cf_norm hb h0 ((Real.sqrt n)⁻¹ • t) ha.le (by rw [haS]; linarith)
  rw [haS] at hz
  have hz2 : ‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2 ≤ Real.exp (-(7 / 8) * q) := by
    calc ‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2 ≤ Real.exp (-q / 2 + a / Real.sqrt n * ‖t‖ * q / 4) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = Real.exp (2 * (-q / 2 + a / Real.sqrt n * ‖t‖ * q / 4)) := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (-(7 / 8) * q) := by
          apply Real.exp_le_exp.2
          have : a / Real.sqrt n * ‖t‖ * q ≤ 1 / 4 * q := mul_le_mul_of_nonneg_right hT hq0
          linarith
  have hm : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have hzm : (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) ≤ Real.exp (-(1 / 4) * (n * q)) := by
    calc (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) ≤ Real.exp (-(7 / 8) * q) ^ (n / 2) :=
          pow_le_pow_left₀ (by positivity) hz2 _
      _ = Real.exp (((n / 2 : ℕ) : ℝ) * (-(7 / 8) * q)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(1 / 4) * (n * q)) := by
          apply Real.exp_le_exp.2
          have : (n : ℝ) * q ≤ 3 * ((n / 2 : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_right hm hq0
          nlinarith
  rw [P_split ν β hn1 t, ← hqdef]
  calc (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) ≤
        Real.exp (-(1 / 4) * (n * q)) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) :=
        mul_le_mul_of_nonneg_right hzm (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4) * (n * q + β ^ 2 * ‖t‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring

end Z41

namespace Z41

lemma integrable_expP {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) {β : ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : EuclideanSpace ℝ (Fin k) => Real.exp (-c * quadForm (smoothCov ν β) t t)) := by
  have hcb : 0 < c * β ^ 2 := by positivity
  have hq : Continuous (fun t : EuclideanSpace ℝ (Fin k) => quadForm (smoothCov ν β) t t) := by
    unfold quadForm; fun_prop
  refine (integrable_exp_sq' (k := k) hcb).mono'
    ((Real.continuous_exp.comp (continuous_const.mul hq)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have h1 : quadForm (smoothCov ν β) t t = quadForm (covMat ν) t t + β ^ 2 * ‖t‖ ^ 2 := by
    unfold smoothCov; exact Z61.qf_add_smul_one _ _ _
  have h2 := (covq_le hb h0 t).1
  rw [h1]; nlinarith

lemma far_bound {k : ℕ} (hk : 1 ≤ k) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ} (hβ : β ≠ 0) :
    ∫ t : EuclideanSpace ℝ (Fin k), (if 2 ≤ n ∧ 1 / (2 * (a / Real.sqrt n)) < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0) ≤
      (volume.real (cube k ((1 / (8 * (a / Real.sqrt n))) / Real.sqrt k)))⁻¹ *
        Real.exp (-(β ^ 2 / 4) * (1 / (8 * (a / Real.sqrt n))) ^ 2) *
        (∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 4) * quadForm (smoothCov ν β) t t)) *
        ∫ δ : EuclideanSpace ℝ (Fin k), Real.exp (-((β ^ 2 / 4) / 4) * ‖δ‖ ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnR
  have hkR : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  set r := 1 / (8 * (a / Real.sqrt n)) with hr
  have hr0 : 0 < r := by positivity
  set ρ := r / Real.sqrt k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  haveI := Z41S.symMeas_prob ν (n / 2) (Real.sqrt n)⁻¹ (β / Real.sqrt 2)
  set Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun t =>
    (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) *
      Real.exp (-((β / Real.sqrt 2) ^ 2 * ‖t‖ ^ 2) / 2) with hΨ
  have hb2 : (β / Real.sqrt 2) ^ 2 = β ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hΨe : ∀ t : EuclideanSpace ℝ (Fin k), Ψ t =
      (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) := by
    intro t; simp only [hΨ, hb2]; congr 2; ring
  have hchar : ∀ t, charFun (Z41S.symMeas ν (n / 2) (Real.sqrt n)⁻¹ (β / Real.sqrt 2)) t = (Ψ t : ℂ) :=
    fun t => Z41S.charFun_symMeas ν (n / 2) _ _ t
  have hΨ0 : ∀ t, 0 ≤ Ψ t := fun t => by simp only [hΨ]; positivity
  have hvol : volume (cube k ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := cube_vol k hρ0
  have hB0 : 0 < volume.real (cube k ρ) := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]; positivity
  have hBf : volume (cube k ρ) < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hBr : ∀ u ∈ cube k ρ, ‖u‖ ≤ r := by
    intro u hu
    have := cube_norm k hρ0 u hu
    rw [hρ, mul_div_cancel₀ _ hkR.ne'] at this
    exact this
  have hγ : 0 < β ^ 2 / 4 := by positivity
  have hW := Z41W.window (Z41S.symMeas ν (n / 2) (Real.sqrt n)⁻¹ (β / Real.sqrt 2)) Ψ hchar hΨ0
    (cube k ρ) hr0.le hγ (cube_meas k ρ) hBr hB0 hBf
  have hint : (fun t : EuclideanSpace ℝ (Fin k) => (if 2 ≤ n ∧ 1 / (2 * (a / Real.sqrt n)) < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0)) =
      Set.indicator {t : EuclideanSpace ℝ (Fin k) | 4 * r < ‖t‖}
        (fun t => Ψ t * Real.exp (-(β ^ 2 / 4) * ‖t‖ ^ 2)) := by
    funext t
    have h4r : 4 * r = 1 / (2 * (a / Real.sqrt n)) := by rw [hr]; field_simp; ring
    simp only [Set.indicator, Set.mem_ofPred_eq, h4r]
    by_cases h : 1 / (2 * (a / Real.sqrt n)) < ‖t‖
    · rw [if_pos ⟨hn, h⟩, if_pos h, hΨe]; congr 2; ring
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  rw [hint]
  refine hW.trans ?_
  have hball : ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (2 * r), Ψ t ≤
      ∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 4) * quadForm (smoothCov ν β) t t) := by
    have hI := integrable_expP ν hb h0 hβ (c := 1 / 4) (by norm_num)
    refine (setIntegral_mono_on ?_ hI.integrableOn measurableSet_closedBall (fun t ht => ?_)).trans
      (setIntegral_le_integral hI (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le))
    · have hc : Continuous Ψ := by
        have : Ψ = fun t => (charFun (Z41S.symMeas ν (n / 2) (Real.sqrt n)⁻¹ (β / Real.sqrt 2)) t).re := by
          funext t; rw [hchar]; simp
        rw [this]; exact Complex.continuous_re.comp continuous_charFun
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · rw [hΨe]
      apply psi_small ν ha hb h0 hn β t
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      refine ht.trans (le_of_eq ?_)
      rw [hr]; field_simp; ring
  have hc0 : 0 ≤ (volume.real (cube k ρ))⁻¹ * Real.exp (-(β ^ 2 / 4) * r ^ 2) := by positivity
  have hd0 : 0 ≤ ∫ δ : EuclideanSpace ℝ (Fin k), Real.exp (-((β ^ 2 / 4) / 4) * ‖δ‖ ^ 2) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball hc0) hd0

end Z41

end SZ41F


-- ===== Z41G =====
section SZ41G

open MeasureTheory UniformKIV ProbabilityTheory
open scoped Matrix

namespace Z41

lemma cG (k : ℕ) {c dD : ℝ} (hc : 0 < c) (hd : 0 < dD) :
    ((2 * Real.pi) ^ k)⁻¹ * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * c) ^ k * dD))) =
      (Real.sqrt ((2 * c) ^ k))⁻¹ * (1 / Real.sqrt ((2 * Real.pi) ^ k * dD)) := by
  have h1 : (0 : ℝ) < (2 * Real.pi) ^ k := by positivity
  rw [show (2 * Real.pi) ^ k * ((2 * c) ^ k * dD) = (2 * c) ^ k * ((2 * Real.pi) ^ k * dD) by ring,
    Real.sqrt_mul (by positivity)]
  field_simp

lemma giso (k : ℕ) {c X : ℝ} (hc : 0 < c) (hX : 0 ≤ X) (h : 2 * Real.pi / c ≤ X ^ 2) :
    (2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * c) ^ k * 1)) * Real.sqrt (2 ^ k) ≤ X ^ k := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have e : (2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * c) ^ k * 1)) * Real.sqrt (2 ^ k) =
      Real.sqrt ((2 * Real.pi / c) ^ k) := by
    rw [mul_one, Real.sqrt_mul (by positivity), div_pow, Real.sqrt_div' _ (by positivity)]
    have h1 : Real.sqrt ((2 * Real.pi) ^ k) ^ 2 = (2 * Real.pi) ^ k := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((2 * c) ^ k) = Real.sqrt (2 ^ k) * Real.sqrt (c ^ k) := by
      rw [mul_pow, Real.sqrt_mul (by positivity)]
    have h3 : 0 < Real.sqrt ((2 * Real.pi) ^ k) := Real.sqrt_pos.2 (by positivity)
    have h4 : 0 < Real.sqrt (2 ^ k) := Real.sqrt_pos.2 (by positivity)
    have h5 : 0 < Real.sqrt (c ^ k) := Real.sqrt_pos.2 (by positivity)
    rw [h2]
    field_simp
    nlinarith [h1]
  rw [e, show X ^ k = Real.sqrt ((X ^ 2) ^ k) by rw [← pow_mul, mul_comm, pow_mul,
    Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) h k)

lemma bern (k : ℕ) (hk : 1 ≤ k) : (3 / 8 : ℝ) ≤ (2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (1 / 2 - 5 / (16 * (k : ℝ))) = 1 + (-(5 / (8 * k))) := by field_simp; ring
  rw [e]
  have h := one_add_mul_le_pow (a := -(5 / (8 * (k : ℝ)))) (by
    have : 5 / (8 * (k : ℝ)) ≤ 5 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith) k
  have : (k : ℝ) * -(5 / (8 * k)) = -(5 / 8) := by field_simp
  linarith

end Z41

namespace Z41

lemma expA2 {k : ℕ} (hk : 1 ≤ k) {τ L b2 : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (hτL : Real.exp (-L) = τ)
    (hb : 16384 * (k : ℝ) ^ 3 * τ ^ 2 * L ≤ b2) :
    2 * Real.exp (-(b2 * (1 / (4 * k * τ)) ^ 2) / 8) * 2 ^ k ≤ τ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1024 * k * L ≤ b2 * (1 / (4 * k * τ)) ^ 2 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h3 : (2 : ℝ) ^ (k + 1) ≤ Real.exp (k + 1) := by
    calc (2 : ℝ) ^ (k + 1) ≤ Real.exp 1 ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp (k + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc 2 * Real.exp (-(b2 * (1 / (4 * k * τ)) ^ 2) / 8) * 2 ^ k =
        2 ^ (k + 1) * Real.exp (-(b2 * (1 / (4 * k * τ)) ^ 2) / 8) := by ring
    _ ≤ Real.exp (k + 1) * Real.exp (-(1024 * k * L) / 8) := by
        apply mul_le_mul h3 _ (Real.exp_pos _).le (Real.exp_pos _).le
        apply Real.exp_le_exp.2; linarith
    _ ≤ Real.exp (-L) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2
        nlinarith
    _ = τ := hτL

lemma expFar {k : ℕ} (hk : 1 ≤ k) {τ L b2 : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (hτL : Real.exp (-L) = τ)
    (hb : 16384 * (k : ℝ) ^ 3 * τ ^ 2 * L ≤ b2) :
    Real.exp (-(b2 / 4) * (1 / (8 * τ)) ^ 2) ≤ τ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 64 * L ≤ b2 / 4 * (1 / (8 * τ)) ^ 2 := by
    rw [div_pow, one_pow, show b2 / 4 * (1 / (8 * τ) ^ 2) = b2 / (256 * τ ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have : 16384 * τ ^ 2 * L ≤ 16384 * (k : ℝ) ^ 3 * τ ^ 2 * L := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hkR
      have h0 : 0 ≤ 16384 * τ ^ 2 * L := by positivity
      nlinarith
    nlinarith
  rw [← hτL] at ⊢
  calc Real.exp (-(b2 / 4) * (1 / (8 * Real.exp (-L))) ^ 2) = Real.exp (-(b2 / 4) * (1 / (8 * τ)) ^ 2) := by
        rw [hτL]
    _ ≤ Real.exp (-L) := by apply Real.exp_le_exp.2; nlinarith
    _ = Real.exp (-L) := rfl

lemma geomFar {k : ℕ} (hk : 1 ≤ k) {τ L b2 : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L)
    (hb : 16384 * (k : ℝ) ^ 3 * τ ^ 2 * L ≤ b2) :
    2 * Real.pi / (b2 / 4 / 4) ≤ (2 * (1 / (8 * τ) / Real.sqrt k)) ^ 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 < b2 := lt_of_lt_of_le (by positivity) hb
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  rw [show (2 : ℝ) ^ 2 * (1 ^ 2 / (8 * τ) ^ 2 / k) * (b2 / 4 / 4) = b2 / (256 * τ ^ 2 * k) by
    field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  have hpi := Real.pi_lt_four
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    have : (k : ℝ) ^ 3 = k * k ^ 2 := by ring
    rw [this]; nlinarith
  have hx : 0 < τ ^ 2 * k := by positivity
  have h1 : τ ^ 2 * k ≤ (k : ℝ) ^ 3 * τ ^ 2 * L := by
    have : τ ^ 2 * k ≤ τ ^ 2 * k ^ 3 := mul_le_mul_of_nonneg_left hk3 (by positivity)
    have h2 : τ ^ 2 * (k : ℝ) ^ 3 ≤ τ ^ 2 * k ^ 3 * L := le_mul_of_one_le_right (by positivity) hL
    nlinarith
  nlinarith

end Z41

namespace Z41

lemma F3_integrable {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    (n : ℕ) {β : ℝ} (hβ : β ≠ 0) (c : ℝ) :
    Integrable (fun t : EuclideanSpace ℝ (Fin k) => (if 2 ≤ n ∧ c < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0)) := by
  have hS : MeasurableSet {t : EuclideanSpace ℝ (Fin k) | 2 ≤ n ∧ c < ‖t‖} := by
    rw [Set.setOf_and]
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const continuous_norm.measurable)
  have hcf : Continuous (fun t : EuclideanSpace ℝ (Fin k) => charFun ν ((Real.sqrt n)⁻¹ • t)) :=
    (continuous_charFun (μ := ν)).comp (continuous_const_smul _)
  have hg : Continuous (fun t : EuclideanSpace ℝ (Fin k) =>
      (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4)) := by fun_prop
  have e : (fun t : EuclideanSpace ℝ (Fin k) => (if 2 ≤ n ∧ c < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0)) =
      Set.indicator {t : EuclideanSpace ℝ (Fin k) | 2 ≤ n ∧ c < ‖t‖} (fun t =>
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4)) := by
    funext t; simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [e]
  have hb : 0 < β ^ 2 / 4 := by positivity
  refine ((integrable_exp_sq' (k := k) hb).mono' (hg.aestronglyMeasurable) (Filter.Eventually.of_forall
    fun t => ?_)).indicator hS
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) ≤ 1 :=
    pow_le_one₀ (by positivity) (by
      have := norm_charFun_le_one (μ := ν) ((Real.sqrt n)⁻¹ • t)
      nlinarith [norm_nonneg (charFun ν ((Real.sqrt n)⁻¹ • t))])
  have h2 : Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ β ^ 2 * ‖t‖ ^ 2 := by positivity
    linarith)
  calc (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
        Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) ≤ 1 * 1 * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) := by
        gcongr
    _ = Real.exp (-(β ^ 2 / 4) * ‖t‖ ^ 2) := by rw [one_mul, one_mul]; congr 1; ring

end Z41

namespace Z41

set_option maxHeartbeats 1000000 in
theorem _root_.solution :
    ∃ c1 c2 c7 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c7 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      1 ≤ k → 0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β σ0 : ℝ, 0 < σ0 →
      c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        |smoothDensity n ν β x - gaussDens (smoothCov ν β) x| ≤
          c7 * ((k : ℝ) * Real.sqrt k * (a / Real.sqrt n) / σ0 + a / Real.sqrt n) /
            Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) := by
  refine ⟨1, 16384, 12, one_pos, by norm_num, by norm_num, ?_⟩
  intro k ν _ a hk ha hb h0 n hn _ hτe β σ0 hσ0 hβ2 hσ x
  have hnR : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτ : 0 < a / Real.sqrt n := div_pos ha hnR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the logarithm
  have hlog : Real.log (a / Real.sqrt n) ≤ -1 := by
    rw [← Real.log_exp (-1)]; exact Real.log_le_log hτ hτe
  have hL : 1 ≤ |Real.log (a / Real.sqrt n)| := by rw [abs_of_neg (by linarith)]; linarith
  have hτL : Real.exp (-|Real.log (a / Real.sqrt n)|) = a / Real.sqrt n := by
    rw [abs_of_neg (by linarith), neg_neg, Real.exp_log hτ]
  have hb2pos : 0 < β ^ 2 := lt_of_lt_of_le (by positivity) hβ2
  have hβ : β ≠ 0 := by rintro rfl; simp at hb2pos
  have hτb : (a / Real.sqrt n) ^ 2 ≤ β ^ 2 := by
    have : (a / Real.sqrt n) ^ 2 ≤ 16384 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 *
        |Real.log (a / Real.sqrt n)| := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hkR
      have h2 : 0 ≤ (a / Real.sqrt n) ^ 2 := sq_nonneg _
      have : (1 : ℝ) ≤ 16384 * (k : ℝ) ^ 3 * |Real.log (a / Real.sqrt n)| := by nlinarith
      nlinarith
    linarith
  -- the covariance
  have hPD : (smoothCov ν β).PosDef := pd_of_lower (Z61.smoothCov_isSymm ν β) (by positivity) hσ
  have hdet : 0 < (smoothCov ν β).det := hPD.det_pos
  set K := 1 / Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) with hK
  have hK0 : 0 < K := by positivity
  -- Gaussian integrals
  have hα : 0 < 1 / 2 - 5 / (16 * (k : ℝ)) := by
    have : 5 / (16 * (k : ℝ)) ≤ 5 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have gA : ∫ t : EuclideanSpace ℝ (Fin k),
      Real.exp (-(1 / 2 - 5 / (16 * (k : ℝ))) * quadForm (smoothCov ν β) t t) =
      (2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k *
        ((2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k * (smoothCov ν β).det)) := gint hPD hα
  have gB : ∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 8) * quadForm (smoothCov ν β) t t) =
      (2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (1 / 8)) ^ k * (smoothCov ν β).det)) :=
    gint hPD (by norm_num)
  have gC := gint hPD (c := 1 / 4) (by norm_num)
  -- step 1 : Fourier
  have hrep := rep_bound n ν hβ hσ0 hσ x
  -- step 2 : pointwise and integration
  set F3 : EuclideanSpace ℝ (Fin k) → ℝ := fun t => (if 2 ≤ n ∧ 1 / (2 * (a / Real.sqrt n)) < ‖t‖ then
        (‖charFun ν ((Real.sqrt n)⁻¹ • t)‖ ^ 2) ^ (n / 2) * Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) *
          Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 4) else 0) with hF3
  set A1 := 5 * ((a / Real.sqrt n) * k * Real.sqrt k / σ0) with hA1
  set A2 := 2 * Real.exp (-(β ^ 2 * (1 / (4 * k * (a / Real.sqrt n))) ^ 2) / 8) with hA2
  have iA := integrable_expP ν hb h0 hβ hα
  have iB := integrable_expP ν hb h0 hβ (c := 1 / 8) (by norm_num)
  have iF : Integrable F3 := F3_integrable ν n hβ (1 / (2 * (a / Real.sqrt n)))
  have hint : ∫ t : EuclideanSpace ℝ (Fin k),
      ‖(charFun ν ((Real.sqrt n)⁻¹ • t)) ^ n * ((Real.exp (-(β ^ 2 * ‖t‖ ^ 2) / 2) : ℝ) : ℂ) -
          ((Real.exp (-quadForm (smoothCov ν β) t t / 2) : ℝ) : ℂ)‖ ≤
      A1 * (∫ t : EuclideanSpace ℝ (Fin k),
          Real.exp (-(1 / 2 - 5 / (16 * (k : ℝ))) * quadForm (smoothCov ν β) t t)) +
        A2 * (∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 8) * quadForm (smoothCov ν β) t t)) +
        ∫ t, F3 t := by
    have e : ∫ t : EuclideanSpace ℝ (Fin k),
        (A1 * Real.exp (-(1 / 2 - 5 / (16 * (k : ℝ))) * quadForm (smoothCov ν β) t t) +
          A2 * Real.exp (-(1 / 8) * quadForm (smoothCov ν β) t t) + F3 t) =
        A1 * (∫ t : EuclideanSpace ℝ (Fin k),
          Real.exp (-(1 / 2 - 5 / (16 * (k : ℝ))) * quadForm (smoothCov ν β) t t)) +
        A2 * (∫ t : EuclideanSpace ℝ (Fin k), Real.exp (-(1 / 8) * quadForm (smoothCov ν β) t t)) +
        ∫ t, F3 t := by
      have h1 := integral_add ((iA.const_mul A1).add (iB.const_mul A2)) iF
      have h2 := integral_add (iA.const_mul A1) (iB.const_mul A2)
      simp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_const_mul, integral_const_mul]
    rw [← e]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
      (((iA.const_mul _).add (iB.const_mul _)).add iF)
    refine Filter.Eventually.of_forall fun t => ?_
    have := pointwise hk ν ha hb h0 hn hσ0 hτb hσ t
    simp only [Pi.add_apply]
    rw [show -(1 / 8 : ℝ) * quadForm (smoothCov ν β) t t = -quadForm (smoothCov ν β) t t / 8 by ring]
    exact this
  -- step 3 : the far region
  have hfar : ((2 * Real.pi) ^ k)⁻¹ * ∫ t, F3 t ≤ (a / Real.sqrt n) * K := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : ∫ t, F3 t = 0 := by
        have e : F3 = fun _ => 0 := by
          funext t; simp only [hF3]; rw [if_neg (fun h => by omega)]
        rw [e, integral_zero]
      rw [this, mul_zero]; positivity
    · have hfb := far_bound hk ν ha hb h0 hn2 hβ
      rw [← hF3] at hfb
      have gI := gint (Matrix.PosDef.one (n := Fin k) (R := ℝ)) (c := β ^ 2 / 4 / 4) (by positivity)
      simp only [Matrix.det_one] at gI
      have hq1 : ∀ δ : EuclideanSpace ℝ (Fin k), quadForm (1 : Matrix (Fin k) (Fin k) ℝ) δ δ = ‖δ‖ ^ 2 := by
        intro δ; have := qf_iso (k := k) 1 δ; rw [one_smul, one_mul] at this; exact this
      simp only [hq1] at gI
      rw [gI, gC] at hfb
      set r := 1 / (8 * (a / Real.sqrt n))
      have hρ0 : 0 ≤ r / Real.sqrt k := by positivity
      have hvol : volume.real (cube k (r / Real.sqrt k)) = (2 * (r / Real.sqrt k)) ^ k := by
        rw [measureReal_def, cube_vol k hρ0, ENNReal.toReal_ofReal (by positivity)]
      rw [hvol] at hfb
      have hgeo := giso k (c := β ^ 2 / 4 / 4) (X := 2 * (r / Real.sqrt k)) (by positivity)
        (by positivity) (geomFar hk hτ hL (by simpa using hβ2))
      have hexp := expFar hk hτ hL hτL (by simpa using hβ2)
      have hcg := cG k (c := 1 / 4) (by norm_num) hdet
      rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at hcg
      have hs2 : (Real.sqrt ((1 / 2 : ℝ) ^ k))⁻¹ = Real.sqrt (2 ^ k) := by
        rw [← Real.sqrt_inv, one_div, inv_pow, inv_inv]
      rw [hs2, ← hK] at hcg
      have hX : 0 < (2 * (r / Real.sqrt k)) ^ k := by positivity
      calc ((2 * Real.pi) ^ k)⁻¹ * ∫ t, F3 t ≤ ((2 * Real.pi) ^ k)⁻¹ *
            (((2 * (r / Real.sqrt k)) ^ k)⁻¹ * Real.exp (-(β ^ 2 / 4) * r ^ 2) *
              ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (1 / 4)) ^ k *
                (smoothCov ν β).det))) *
              ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (β ^ 2 / 4 / 4)) ^ k * 1)))) :=
            mul_le_mul_of_nonneg_left hfb (by positivity)
        _ = ((2 * (r / Real.sqrt k)) ^ k)⁻¹ * Real.exp (-(β ^ 2 / 4) * r ^ 2) *
              (((2 * Real.pi) ^ k)⁻¹ * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k *
                ((1 / 2) ^ k * (smoothCov ν β).det)))) *
              ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (β ^ 2 / 4 / 4)) ^ k * 1))) := by
            norm_num; ring
        _ = Real.exp (-(β ^ 2 / 4) * r ^ 2) * K * (((2 * (r / Real.sqrt k)) ^ k)⁻¹ *
              ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (β ^ 2 / 4 / 4)) ^ k * 1)) *
                Real.sqrt (2 ^ k))) := by rw [hcg]; ring
        _ ≤ (a / Real.sqrt n) * K * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hexp hK0.le) _ (by positivity) (by positivity)
            rw [inv_mul_le_one₀ hX]; exact hgeo
        _ = (a / Real.sqrt n) * K := mul_one _
  -- step 4 : numerics
  have hcA := cG k hα hdet
  have hcB := cG k (c := 1 / 8) (by norm_num) hdet
  rw [← hK] at hcA hcB
  have hbern := bern k hk
  have hsA : (Real.sqrt ((2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) (by norm_num)]
    rw [show (2 : ℝ)⁻¹ = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsB : (Real.sqrt ((2 * (1 / 8 : ℝ)) ^ k))⁻¹ = 2 ^ k := by
    rw [show 2 * (1 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
      Real.sqrt_sq (by positivity), one_div, inv_pow, inv_inv]
  rw [hsB] at hcB
  have hA2b := expA2 hk hτ hL hτL (by simpa using hβ2)
  rw [← hA2] at hA2b
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  rw [gA, gB] at hint
  calc |smoothDensity n ν β x - gaussDens (smoothCov ν β) x|
      ≤ ((2 * Real.pi) ^ k)⁻¹ * (A1 * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k *
          ((2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k * (smoothCov ν β).det))) +
          A2 * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k * ((2 * (1 / 8)) ^ k *
            (smoothCov ν β).det))) + ∫ t, F3 t) :=
        hrep.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    _ = A1 * (((2 * Real.pi) ^ k)⁻¹ * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k *
          ((2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k * (smoothCov ν β).det)))) +
        A2 * (((2 * Real.pi) ^ k)⁻¹ * ((2 * Real.pi) ^ k / Real.sqrt ((2 * Real.pi) ^ k *
          ((2 * (1 / 8)) ^ k * (smoothCov ν β).det)))) +
        ((2 * Real.pi) ^ k)⁻¹ * ∫ t, F3 t := by ring
    _ ≤ A1 * (2 * K) + (a / Real.sqrt n) * K + (a / Real.sqrt n) * K := by
        rw [hcA, hcB]
        have h1 : A1 * ((Real.sqrt ((2 * (1 / 2 - 5 / (16 * (k : ℝ)))) ^ k))⁻¹ * K) ≤ A1 * (2 * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsA hK0.le) hA10
        have h2 : A2 * (2 ^ k * K) ≤ (a / Real.sqrt n) * K := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA2b hK0.le
        linarith
    _ ≤ 12 * ((k : ℝ) * Real.sqrt k * (a / Real.sqrt n) / σ0 + a / Real.sqrt n) /
          Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) := by
        have eK : ∀ y : ℝ, y / Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) = y * K :=
          fun y => by rw [hK]; ring
        rw [hA1, eK]
        have hx : 0 ≤ (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) / σ0 := by positivity
        have e : 5 * (a / Real.sqrt n * k * Real.sqrt k / σ0) =
            5 * ((k : ℝ) * Real.sqrt k * (a / Real.sqrt n) / σ0) := by ring
        rw [e]
        nlinarith [mul_nonneg hx hK0.le, mul_nonneg hτ.le hK0.le]

end Z41

end SZ41G

