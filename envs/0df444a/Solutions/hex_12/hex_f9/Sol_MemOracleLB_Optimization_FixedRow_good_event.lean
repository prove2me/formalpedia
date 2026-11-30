-- Prove2me | solution 1 for MemOracleLB.Optimization.FixedRow.good_event
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:51.233215+00:00
-- url     : https://prove2.me/submissions/c5e9af42-77ab-4094-9fcb-5f450ba9d36a

import Mathlib
import Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow
import Theorems.hex_6f.hex_82.Thm_TraceEstimation_ProjectionRank_chi_squared_tail
import Theorems.hex_c1.hex_3d.Thm_GaussianMatrix_rotation_invariance
import Theorems.hex_6b.hex_3f.Thm_GaussianMatrix_full_rank_ae
import Theorems.hex_17.hex_0f.Thm_GaussianMatrix_gaussian_dist_colspace_small_ball
import Theorems.hex_5a.hex_24.Thm_GaussianMatrix_residual_law

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MemOracleLB.Optimization.K2

noncomputable def gam (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianReal 0 1)

instance gam_prob (k : ℕ) : IsProbabilityMeasure (gam k) := by unfold gam; infer_instance

lemma chi_upper (k : ℕ) (hk : 0 < k) :
    gam k {g | 4 * (k : ℝ) ≤ g ⬝ᵥ g} ≤ ENNReal.ofReal (2 * Real.exp (-((k : ℝ) / 24))) := by
  have h := TraceEstimation.ProjectionRank.chi_squared_tail k hk (1/2) (by norm_num) le_rfl
  have hsub : {g : Fin k → ℝ | 4 * (k : ℝ) ≤ g ⬝ᵥ g} ⊆
      {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, dotProduct] at hg ⊢
    have e : ∑ l, g l ^ 2 = ∑ l, g l * g l := by simp [sq]
    rw [e, abs_of_nonneg (by nlinarith)]
    have : (0:ℝ) ≤ k := by positivity
    nlinarith
  calc gam k _ ≤ gam k {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|} := measure_mono hsub
    _ = ENNReal.ofReal ((gam k).real {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        convert h using 3
        · rfl
        · ring

lemma chi_lower (k : ℕ) (hk : 0 < k) :
    gam k {g | g ⬝ᵥ g ≤ (k : ℝ) / 4} ≤ ENNReal.ofReal (2 * Real.exp (-((k : ℝ) / 24))) := by
  have h := TraceEstimation.ProjectionRank.chi_squared_tail k hk (1/2) (by norm_num) le_rfl
  have hsub : {g : Fin k → ℝ | g ⬝ᵥ g ≤ (k : ℝ) / 4} ⊆
      {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, dotProduct] at hg ⊢
    have e : ∑ l, g l ^ 2 = ∑ l, g l * g l := by simp [sq]
    have : (0:ℝ) ≤ k := by positivity
    rw [e, abs_of_nonpos (by nlinarith)]
    nlinarith
  calc gam k _ ≤ gam k {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|} := measure_mono hsub
    _ = ENNReal.ofReal ((gam k).real {g | 1/2 * (k : ℝ) ≤ |∑ l, g l ^ 2 - k|}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        convert h using 3
        · rfl
        · ring

/-- Orthogonal invariance of the standard Gaussian vector. -/
lemma gam_map_orth {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (hV : Vᵀ * V = 1) :
    (gam k).map (fun g => Vᵀ *ᵥ g) = gam k := by
  have hU : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 := by simp
  have hrot := GaussianMatrix.rotation_invariance (1 : Matrix (Fin 1) (Fin 1) ℝ) V hU hV
  have he : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Fin k → ℝ))
      (GaussianMatrix.gaussianMatrix 1 k) (gam k) := measurePreserving_funUnique (gam k) (Fin 1)
  have hr : (fun G : Fin 1 → Fin k → ℝ => Matrix.of.symm ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
      Matrix.of G * V)) = fun G i j => ∑ l, G i l * V l j := by
    funext G i j; simp [Matrix.mul_apply]
  rw [hr] at hrot
  have hcomp : (fun g => Vᵀ *ᵥ g) ∘ (MeasurableEquiv.funUnique (Fin 1) (Fin k → ℝ)) =
      (MeasurableEquiv.funUnique (Fin 1) (Fin k → ℝ)) ∘
        (fun G : Fin 1 → Fin k → ℝ => fun i j => ∑ l, G i l * V l j) := by
    funext G
    ext j
    simp [MeasurableEquiv.funUnique, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hmeasf : Measurable (fun g : Fin k → ℝ => Vᵀ *ᵥ g) := by fun_prop
  have hmeasr : Measurable (fun G : Fin 1 → Fin k → ℝ => fun i j => ∑ l, G i l * V l j) := by
    fun_prop
  rw [← he.map_eq, Measure.map_map hmeasf he.measurable, hcomp,
    ← Measure.map_map he.measurable hmeasr, hrot]

/-- The Householder reflection matrix of a unit vector. -/
noncomputable def hh {k : ℕ} (y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - (2 : ℝ) • vecMulVec y y

lemma hh_transpose {k : ℕ} (y : Fin k → ℝ) : (hh y)ᵀ = hh y := by
  unfold hh
  rw [transpose_sub, transpose_smul, transpose_one]
  congr 2
  ext i j; simp [vecMulVec_apply, mul_comm]

lemma hh_orth {k : ℕ} (y : Fin k → ℝ) (hy : y ⬝ᵥ y = 1) : (hh y)ᵀ * hh y = 1 := by
  rw [hh_transpose]
  unfold hh
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm,
    vecMulVec_mul_vecMulVec, hy, one_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma hh_mulVec {k : ℕ} (y g : Fin k → ℝ) : hh y *ᵥ g = g - (2 * (y ⬝ᵥ g)) • y := by
  unfold hh
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i; simp [smul_eq_mul]; ring

/-- Law of a one-dimensional projection of the standard Gaussian vector. -/
lemma gam_map_dot {k : ℕ} (y : Fin k → ℝ) (hy : y ⬝ᵥ y = 1) :
    (gam k).map (fun g => y ⬝ᵥ g) = gaussianReal 0 1 := by
  have h1 : (gam k).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
    map_pi_eq_stdGaussian
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 y)
  have hcomp : (fun g : Fin k → ℝ => y ⬝ᵥ g) = L ∘ (WithLp.toLp 2) := by
    funext g
    simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm : ‖L‖ = 1 := by
    simp only [L, innerSL_apply_norm]
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show (∑ i, y i ^ 2) = y ⬝ᵥ y by simp [dotProduct, sq], hy, Real.sqrt_one]
  rw [hcomp, ← Measure.map_map L.continuous.measurable (by fun_prop), h1,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hnorm]
  simp

lemma gauss_small_ball : gaussianReal 0 1 {z : ℝ | z ^ 2 < 1 / 16} ≤ 1 / 4 := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hsub : {z : ℝ | z ^ 2 < 1 / 16} ⊆ Set.Ioo (-(1/4)) (1/4) := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Set.mem_Ioo]
    constructor <;> nlinarith
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 * Real.pi * ((1 : ℝ≥0) : ℝ) by positivity)
      have := Real.pi_gt_three
      have h0 := Real.sqrt_nonneg (2 * Real.pi * ((1 : ℝ≥0) : ℝ))
      simp only [NNReal.coe_one, mul_one] at hs h0 ⊢
      nlinarith
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
      simp only [NNReal.coe_one]
      nlinarith
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hpos : 0 ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
    calc (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp hpos
      _ ≤ 1 / 2 := by rw [mul_one]; exact hinv
  calc ∫⁻ x in {z : ℝ | z ^ 2 < 1 / 16}, gaussianPDF 0 1 x
      ≤ ∫⁻ x in Set.Ioo (-(1/4 : ℝ)) (1/4), gaussianPDF 0 1 x := lintegral_mono_set hsub
    _ ≤ ∫⁻ x in Set.Ioo (-(1/4 : ℝ)) (1/4), ENNReal.ofReal (1 / 2) := lintegral_mono hpdf
    _ = 1 / 4 := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
      rw [show (1 / 2 * (1 / 4 - -(1 / 4)) : ℝ) = (4:ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp

end MemOracleLB.Optimization.K2


open Matrix

namespace MemOracleLB.Optimization.K2

variable {k : ℕ}

/-- Rows `1, …, k` of a `(k+1) × (k+1)` matrix. -/
def rest (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  B.submatrix Fin.succ id

/-- Least-squares coefficients of row `0` against the other rows. -/
noncomputable def cstar (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Fin k → ℝ :=
  (rest B * (rest B)ᵀ)⁻¹ *ᵥ (rest B *ᵥ B 0)

/-- Residual of row `0` against the span of the other rows. -/
noncomputable def resv (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Fin (k + 1) → ℝ :=
  B 0 - (rest B)ᵀ *ᵥ cstar B

def e0 : Fin (k + 1) → ℝ := Pi.single 0 1

lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma transpose_mulVec_cons (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (a : ℝ) (v : Fin k → ℝ) :
    Bᵀ *ᵥ (Fin.cons a v : Fin (k + 1) → ℝ) = a • B 0 + (rest B)ᵀ *ᵥ v := by
  ext l
  simp [mulVec, dotProduct, Fin.sum_univ_succ, rest, mul_comm]

lemma det_rest_ne {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    (rest B * (rest B)ᵀ).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
  have h1 : (rest B)ᵀ *ᵥ v = 0 := by
    have h2 : v ⬝ᵥ ((rest B * (rest B)ᵀ) *ᵥ v) = 0 := by rw [hv]; simp
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h2
    exact dotProduct_self_eq_zero.mp h2
  have hw : Bᵀ *ᵥ (Fin.cons 0 v : Fin (k + 1) → ℝ) = 0 := by
    rw [transpose_mulVec_cons, h1]; simp
  have hw0 : (Fin.cons 0 v : Fin (k + 1) → ℝ) ≠ 0 := by
    intro h0; apply hv0
    funext j
    have := congrFun h0 j.succ
    simpa using this
  have := exists_mulVec_eq_zero_iff.mp ⟨_, hw0, hw⟩
  rw [det_transpose] at this
  exact hB this

lemma rest_mulVec_resv {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    rest B *ᵥ resv B = 0 := by
  unfold resv cstar
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_rest_ne hB)), one_mulVec, sub_self]

lemma b0_dot_resv {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    B 0 ⬝ᵥ resv B = resv B ⬝ᵥ resv B := by
  nth_rewrite 2 [resv]
  rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, rest_mulVec_resv hB,
    dotProduct_zero, sub_zero]

lemma resv_sq_eq {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    resv B ⬝ᵥ resv B = B 0 ⬝ᵥ B 0 -
      (rest B *ᵥ B 0) ⬝ᵥ ((rest B * (rest B)ᵀ)⁻¹ *ᵥ (rest B *ᵥ B 0)) := by
  rw [← b0_dot_resv hB]
  nth_rewrite 1 [resv]
  rw [dotProduct_sub, dotProduct_mulVec, vecMul_transpose]
  rfl

lemma resv_ne {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) : resv B ≠ 0 := by
  intro h
  have hw : Bᵀ *ᵥ (Fin.cons (-1) (cstar B) : Fin (k + 1) → ℝ) = 0 := by
    rw [transpose_mulVec_cons]
    have : B 0 = (rest B)ᵀ *ᵥ cstar B := by
      have := h; unfold resv at this; exact sub_eq_zero.mp this
    rw [this]; simp
  have hw0 : (Fin.cons (-1) (cstar B) : Fin (k + 1) → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have := exists_mulVec_eq_zero_iff.mp ⟨_, hw0, hw⟩
  rw [det_transpose] at this
  exact hB this

lemma resv_sq_pos {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    0 < resv B ⬝ᵥ resv B := by
  rcases (dot_self_nonneg (resv B)).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) (resv_ne hB)

lemma inv_e0 {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    B⁻¹ *ᵥ e0 = (resv B ⬝ᵥ resv B)⁻¹ • resv B := by
  have hpos := resv_sq_pos hB
  have hBx : B *ᵥ ((resv B ⬝ᵥ resv B)⁻¹ • resv B) = e0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      change _ * (B 0 ⬝ᵥ resv B) = _
      rw [b0_dot_resv hB, inv_mul_cancel₀ hpos.ne']
      simp [e0]
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have := congrFun (rest_mulVec_resv hB) j
      change _ * (B j.succ ⬝ᵥ resv B) = _
      change (rest B j ⬝ᵥ resv B) = 0 at this
      have h2 : rest B j = B j.succ := rfl
      rw [← h2, this]
      simp [e0]
  rw [← hBx, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec]

lemma sq_inv_e0 {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ *ᵥ e0) ⬝ᵥ (B⁻¹ *ᵥ e0) = (resv B ⬝ᵥ resv B)⁻¹ := by
  have hpos := resv_sq_pos hB
  rw [inv_e0 hB, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

lemma rank_rest {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : B.det ≠ 0) :
    (rest B).rank = k := by
  apply le_antisymm
  · simpa using rank_le_card_height (rest B)
  · have h1 := rank_of_det_ne_zero (det_rest_ne hB)
    simp only [Fintype.card_fin] at h1
    calc k = (rest B * (rest B)ᵀ).rank := h1.symm
      _ ≤ (rest B).rank := rank_mul_le_left _ _

lemma dot_smul_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- If `B` is invertible and nearly kills `x`, then `B⁻¹` is large on some unit vector. -/
lemma sst_det {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) {ε2 : ℝ} (hε : 0 < ε2)
    (x : Fin n → ℝ) (hx : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) < ε2 * (x ⬝ᵥ x)) :
    ∃ y : Fin n → ℝ, y ⬝ᵥ y = 1 ∧ 1 / ε2 < (B⁻¹ *ᵥ y) ⬝ᵥ (B⁻¹ *ᵥ y) := by
  have hBx : B *ᵥ x ≠ 0 := by
    intro h0
    rw [h0] at hx; simp at hx
    have hx0 : x ≠ 0 := by
      intro hx0; rw [hx0] at hx; simp at hx
    exact hB (exists_mulVec_eq_zero_iff.mp ⟨x, hx0, h0⟩)
  set s := (B *ᵥ x) ⬝ᵥ (B *ᵥ x) with hs
  have hspos : 0 < s := by
    rcases (dot_self_nonneg (B *ᵥ x)).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hBx
  refine ⟨(Real.sqrt s)⁻¹ • (B *ᵥ x), ?_, ?_⟩
  · rw [dot_smul_smul, inv_pow, Real.sq_sqrt hspos.le, ← hs, inv_mul_cancel₀ hspos.ne']
  · rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec,
      dot_smul_smul, inv_pow, Real.sq_sqrt hspos.le]
    rw [div_lt_iff₀ hε, inv_mul_eq_div, div_mul_eq_mul_div, one_lt_div hspos]
    linarith

end MemOracleLB.Optimization.K2


open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MemOracleLB.Optimization.K2

noncomputable abbrev GM (k : ℕ) : Measure (Fin (k + 1) → Fin (k + 1) → ℝ) :=
  GaussianMatrix.gaussianMatrix (k + 1) (k + 1)

lemma inv_mulVec_formula {n : ℕ} (B : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    (Matrix.of B)⁻¹ *ᵥ v =
      fun i => ((Matrix.of B).det)⁻¹ * ∑ j, (Matrix.of B).adjugate i j * v j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec]
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  rfl

lemma measurable_inv_mulVec {n : ℕ} :
    Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => (Matrix.of p.1)⁻¹ *ᵥ p.2) := by
  have h : (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => (Matrix.of p.1)⁻¹ *ᵥ p.2) =
      fun p i => ((Matrix.of p.1).det)⁻¹ * ∑ j, (Matrix.of p.1).adjugate i j * p.2 j := by
    funext p
    exact inv_mulVec_formula p.1 p.2
  rw [h]
  apply measurable_pi_lambda
  intro i
  have hdet : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => (Matrix.of p.1).det) := by
    simp only [Matrix.det_apply]
    fun_prop
  have hadj : ∀ j, Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      (Matrix.of p.1).adjugate i j) := by
    intro j
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
    refine Finset.measurable_sum _ (fun σ _ => ?_)
    refine Measurable.const_smul (Finset.measurable_prod _ (fun l _ => ?_)) _
    by_cases h : σ l = j
    · simp only [h, if_true]; exact measurable_const
    · simp only [h, if_false]; fun_prop
  have h3 : ∀ j, Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.2 j) :=
    fun j => (measurable_pi_apply j).comp measurable_snd
  refine Measurable.mul (Measurable.inv hdet) ?_
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact Measurable.mul (hadj j) (h3 j)

lemma measurable_inv_mulVec_const {n : ℕ} (v : Fin n → ℝ) :
    Measurable (fun B : Fin n → Fin n → ℝ => (Matrix.of B)⁻¹ *ᵥ v) := by
  have h : (fun B : Fin n → Fin n → ℝ => (Matrix.of B)⁻¹ *ᵥ v) =
      fun B i => ((Matrix.of B).det)⁻¹ * ∑ j, (Matrix.of B).adjugate i j * v j := by
    funext B
    exact inv_mulVec_formula B v
  rw [h]
  apply measurable_pi_lambda
  intro i
  have hdet : Measurable (fun B : Fin n → Fin n → ℝ => (Matrix.of B).det) := by
    simp only [Matrix.det_apply]
    fun_prop
  have hadj : ∀ j, Measurable (fun B : Fin n → Fin n → ℝ => (Matrix.of B).adjugate i j) := by
    intro j
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
    refine Finset.measurable_sum _ (fun σ _ => ?_)
    refine Measurable.const_smul (Finset.measurable_prod _ (fun l _ => ?_)) _
    by_cases h : σ l = j
    · simp only [h, if_true]; exact measurable_const
    · simp only [h, if_false]; fun_prop
  refine Measurable.mul (Measurable.inv hdet) ?_
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact Measurable.mul (hadj j) measurable_const

lemma measurable_det_of {n : ℕ} : Measurable (fun B : Fin n → Fin n → ℝ => (Matrix.of B).det) := by
  simp only [Matrix.det_apply]
  fun_prop

lemma det_ne_of_rank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.rank = n) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hb
    apply hv0
    have : v ∈ LinearMap.ker A.mulVecLin := by simpa using hv
    rw [hb] at this; simpa using this
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker)
  have h3 : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  simp only [Module.finrank_fin_fun] at h1
  omega

lemma GM_det_zero (k : ℕ) : GM k {B | (Matrix.of B).det = 0} = 0 := by
  have h := GaussianMatrix.full_rank_ae (k + 1) (k + 1)
  rw [ae_iff] at h
  refine measure_mono_null ?_ h
  intro B hB
  simp only [Set.mem_ofPred_eq] at hB ⊢
  intro hr
  exact det_ne_of_rank _ (by simpa using hr) hB

lemma GM_le_det (k : ℕ) (X : Set (Fin (k + 1) → Fin (k + 1) → ℝ)) :
    GM k X ≤ GM k {B | (Matrix.of B).det ≠ 0 ∧ B ∈ X} := by
  calc GM k X ≤ GM k ({B | (Matrix.of B).det = 0} ∪ {B | (Matrix.of B).det ≠ 0 ∧ B ∈ X}) := by
        apply measure_mono; intro B hB
        by_cases h : (Matrix.of B).det = 0
        · left; exact h
        · right; exact ⟨h, hB⟩
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [GM_det_zero, zero_add]

lemma exists_orth_e0 {k : ℕ} (y : Fin (k + 1) → ℝ) (hy : y ⬝ᵥ y = 1) :
    ∃ Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ e0 = y := by
  by_cases hv : (e0 - y) ⬝ᵥ (e0 - y) = 0
  · refine ⟨1, by simp, ?_⟩
    have := dotProduct_self_eq_zero.mp hv
    rw [one_mulVec]; exact (sub_eq_zero.mp this)
  · have hpos : 0 < (e0 - y) ⬝ᵥ (e0 - y) := lt_of_le_of_ne (dot_self_nonneg _) (Ne.symm hv)
    set v := e0 - y with hvdef
    set nv := v ⬝ᵥ v
    set u := (Real.sqrt nv)⁻¹ • v
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u]
      rw [dot_smul_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    refine ⟨hh u, hh_orth u hu, ?_⟩
    rw [hh_mulVec]
    have he0 : (e0 : Fin (k + 1) → ℝ) ⬝ᵥ e0 = (1 : ℝ) := by simp [e0]
    have hye : y ⬝ᵥ (e0 : Fin (k + 1) → ℝ) = e0 ⬝ᵥ y := dotProduct_comm _ _
    have hnv : nv = 2 - 2 * (e0 ⬝ᵥ y) := by
      simp only [nv, hvdef, sub_dotProduct, dotProduct_sub, he0, hy, hye]; ring
    have hve : v ⬝ᵥ e0 = 1 - e0 ⬝ᵥ y := by
      simp only [hvdef, sub_dotProduct, he0, hye]
    have hcoef : (2 * (u ⬝ᵥ e0)) • u = v := by
      simp only [u]
      rw [smul_dotProduct, smul_eq_mul, smul_smul]
      have hs : Real.sqrt nv * Real.sqrt nv = nv := Real.mul_self_sqrt hpos.le
      have hsp : 0 < Real.sqrt nv := Real.sqrt_pos.mpr hpos
      have : 2 * ((Real.sqrt nv)⁻¹ * v ⬝ᵥ e0) * (Real.sqrt nv)⁻¹ = 1 := by
        rw [hve]
        field_simp
        rw [Real.sq_sqrt hpos.le, hnv]; ring
      rw [this, one_smul]
    rw [hcoef, hvdef]; abel

lemma rot_explicit {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (fun G : Fin n → Fin n → ℝ => Matrix.of.symm (Qᵀ * Matrix.of G * 1)) =
      fun G i j => ∑ l, Q l i * G l j := by
  funext G i j; simp [Matrix.mul_apply]

/-- Rotation invariance: the law of `B⁻¹ y` does not depend on the unit vector `y`. -/
lemma inv_rot {k : ℕ} (y : Fin (k + 1) → ℝ) (hy : y ⬝ᵥ y = 1)
    (S : Set (Fin (k + 1) → ℝ)) (hS : MeasurableSet S) :
    GM k {B | (Matrix.of B)⁻¹ *ᵥ y ∈ S} = GM k {B | (Matrix.of B)⁻¹ *ᵥ e0 ∈ S} := by
  obtain ⟨Q, hQ, hQe⟩ := exists_orth_e0 y hy
  have hrot := GaussianMatrix.rotation_invariance Qᵀ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ) (by simp)
  have hm : Measurable (fun G : Fin (k + 1) → Fin (k + 1) → ℝ =>
      Matrix.of.symm (Qᵀ * Matrix.of G * 1)) := by
    rw [rot_explicit]; fun_prop
  have hT : MeasurableSet {B : Fin (k + 1) → Fin (k + 1) → ℝ | (Matrix.of B)⁻¹ *ᵥ e0 ∈ S} :=
    hS.preimage (measurable_inv_mulVec_const e0)
  have hpre : (fun G : Fin (k + 1) → Fin (k + 1) → ℝ => Matrix.of.symm (Qᵀ * Matrix.of G * 1)) ⁻¹'
      {B | (Matrix.of B)⁻¹ *ᵥ e0 ∈ S} = {B | (Matrix.of B)⁻¹ *ᵥ y ∈ S} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.apply_symm_apply, Matrix.mul_one]
    have hinvQ : (Qᵀ)⁻¹ = Q := Matrix.inv_eq_right_inv hQ
    rw [Matrix.mul_inv_rev, hinvQ, ← mulVec_mulVec, hQe]
  rw [← hpre, ← Measure.map_apply hm hT, hrot]

lemma measurable_sq {α : Type*} [MeasurableSpace α] {n : ℕ} {v : α → Fin n → ℝ}
    (hv : Measurable v) : Measurable (fun a => v a ⬝ᵥ v a) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply i).comp hv))

lemma GM_split (k : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin (k + 1) → ℝ) 0)
      (GM k) ((gam (k + 1)).prod (Measure.pi fun _ : Fin k => gam (k + 1))) :=
  measurePreserving_piFinSuccAbove (fun _ => gam (k + 1)) 0

lemma split_symm_apply {k : ℕ} (b0 : Fin (k + 1) → ℝ) (y : Fin k → Fin (k + 1) → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin (k + 1) → ℝ) 0).symm (b0, y) =
      (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero']
  rfl

lemma GM_fubini (k : ℕ) (T : Set (Fin (k + 1) → Fin (k + 1) → ℝ)) (hT : MeasurableSet T) :
    GM k T = ∫⁻ y, gam (k + 1) {b0 | (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) ∈ T}
      ∂(Measure.pi fun _ : Fin k => gam (k + 1)) := by
  have hmp := GM_split k
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin (k + 1) → ℝ) 0
  have h1 : GM k T = GM k (e ⁻¹' (e.symm ⁻¹' T)) := by
    congr 1; ext B; simp
  rw [h1, hmp.measure_preimage_equiv, Measure.prod_apply_symm (e.symm.measurable hT)]
  congr 1; funext y; congr 1; ext b0
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [split_symm_apply]

lemma cons_zero_row {k : ℕ} (b0 : Fin (k + 1) → ℝ) (y : Fin k → Fin (k + 1) → ℝ) :
    (Matrix.of (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ)) 0 = b0 := by
  show (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) 0 = b0
  exact Fin.cons_zero _ _

lemma cons_rest {k : ℕ} (b0 : Fin (k + 1) → ℝ) (y : Fin k → Fin (k + 1) → ℝ) :
    rest (Matrix.of (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ)) = Matrix.of y := by
  ext i j; simp [rest]

lemma meas_big_set (k : ℕ) (t : ℝ) : MeasurableSet {B : Fin (k + 1) → Fin (k + 1) → ℝ |
    (Matrix.of B).det ≠ 0 ∧ t ^ 2 ≤ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0)} := by
  refine (measurable_det_of (measurableSet_singleton 0).compl).inter ?_
  exact measurableSet_le measurable_const (measurable_sq (measurable_inv_mulVec_const e0))

lemma meas_small_set (k : ℕ) (t : ℝ) : MeasurableSet {B : Fin (k + 1) → Fin (k + 1) → ℝ |
    (Matrix.of B).det ≠ 0 ∧ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ t} := by
  refine (measurable_det_of (measurableSet_singleton 0).compl).inter ?_
  exact measurableSet_le (measurable_sq (measurable_inv_mulVec_const e0)) measurable_const

/-- Small-ball bound: `‖B⁻¹ e₀‖ ≥ t` has probability at most `√e / t`. -/
lemma big_inv (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    GM k {B | (Matrix.of B).det ≠ 0 ∧ t ^ 2 ≤ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0)}
      ≤ ENNReal.ofReal (Real.sqrt (Real.exp 1) / t) := by
  rw [GM_fubini k _ (meas_big_set k t)]
  have htpos : 0 < t := by linarith
  have hsec : ∀ y : Fin k → Fin (k + 1) → ℝ, gam (k + 1) {b0 |
      (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) ∈ {B : Fin (k + 1) → Fin (k + 1) → ℝ |
        (Matrix.of B).det ≠ 0 ∧ t ^ 2 ≤ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0)}}
      ≤ ENNReal.ofReal (Real.sqrt (Real.exp 1) / t) := by
    intro y
    have hrank : ((Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ).rank + 1 ≤ k + 1 := by
      have := rank_le_card_width ((Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ)
      simp only [Fintype.card_fin] at this
      omega
    have hu1 : 1 / t ^ 2 ≤ ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one, div_le_one (by positivity)]; nlinarith
    have hplat := GaussianMatrix.gaussian_dist_colspace_small_ball
      ((Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ) le_rfl hrank (1 / t ^ 2) (by positivity) hu1
    have hval : (Real.exp 1 * (1 / t ^ 2) / ((1 : ℕ) : ℝ)) ^ (((1 : ℕ) : ℝ) / 2) =
        Real.sqrt (Real.exp 1) / t := by
      rw [Nat.cast_one, div_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (Real.exp_pos 1).le,
        Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq htpos.le]
      ring
    rw [hval] at hplat
    refine le_trans (measure_mono ?_) hplat
    intro b0 hb0
    simp only [Set.mem_ofPred_eq] at hb0 ⊢
    obtain ⟨hdet, hle⟩ := hb0
    set B := Matrix.of (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) with hBdef
    have hsq := sq_inv_e0 hdet
    have hpos := resv_sq_pos hdet
    rw [hsq] at hle
    have hrr : resv B ⬝ᵥ resv B ≤ 1 / t ^ 2 := by
      rw [le_inv_comm₀ (by positivity) hpos] at hle
      rwa [one_div]
    have hr : resv B = b0 - (Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ *ᵥ cstar B := by
      unfold resv; rw [hBdef, cons_zero_row, cons_rest]
    have hinf_le : (⨅ c : Fin k → ℝ, Real.sqrt ((b0 - (Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ *ᵥ c) ⬝ᵥ
        (b0 - (Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ *ᵥ c))) ≤
        Real.sqrt (resv B ⬝ᵥ resv B) := by
      rw [hr]
      exact ciInf_le ⟨0, fun _ ⟨c, hc⟩ => hc ▸ Real.sqrt_nonneg _⟩ (cstar B)
    have hinf_nn : 0 ≤ (⨅ c : Fin k → ℝ, Real.sqrt ((b0 - (Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ *ᵥ c) ⬝ᵥ
        (b0 - (Matrix.of y : Matrix (Fin k) (Fin (k + 1)) ℝ)ᵀ *ᵥ c))) :=
      le_ciInf (fun c => Real.sqrt_nonneg _)
    calc _ ≤ (Real.sqrt (resv B ⬝ᵥ resv B)) ^ 2 := pow_le_pow_left₀ hinf_nn hinf_le 2
      _ = resv B ⬝ᵥ resv B := Real.sq_sqrt hpos.le
      _ ≤ 1 / t ^ 2 := hrr
  calc _ ≤ ∫⁻ _y, ENNReal.ofReal (Real.sqrt (Real.exp 1) / t)
        ∂(Measure.pi fun _ : Fin k => gam (k + 1)) := lintegral_mono hsec
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma sq_integral_gaussian : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id] at h
  rw [integral_id_gaussianReal] at h
  simpa using h

lemma chi_markov (d : ℕ) (a : ℝ) (ha : 0 < a) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) {x | a ≤ ∑ j, x j ^ 2} ≤
      ENNReal.ofReal (d / a) := by
  set μ := (Measure.pi fun _ : Fin d => gaussianReal 0 1)
  have hf : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (∑ j, x j ^ 2)) := by fun_prop
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable (ENNReal.ofReal a)
  have hsub : {x : Fin d → ℝ | a ≤ ∑ j, x j ^ 2} ⊆
      {x | ENNReal.ofReal a ≤ ENNReal.ofReal (∑ j, x j ^ 2)} := by
    intro x hx; exact ENNReal.ofReal_le_ofReal hx
  have hint : ∫⁻ x, ENNReal.ofReal (∑ j, x j ^ 2) ∂μ = d := by
    have h1 : ∀ x : Fin d → ℝ, ENNReal.ofReal (∑ j, x j ^ 2) = ∑ j, ENNReal.ofReal (x j ^ 2) :=
      fun x => ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)
    simp_rw [h1]
    rw [lintegral_finsetSum _ (fun j _ => by fun_prop)]
    have h2 : ∀ j : Fin d, ∫⁻ x, ENNReal.ofReal (x j ^ 2) ∂μ = 1 := by
      intro j
      have hmp : MeasurePreserving (Function.eval j) μ (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
      rw [hmp.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (z ^ 2)) (by fun_prop)]
      have hi : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
        have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
        exact this.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z => sq_nonneg z)),
        sq_integral_gaussian, ENNReal.ofReal_one]
    simp [h2]
  have hmain : ENNReal.ofReal a * μ {x | a ≤ ∑ j, x j ^ 2} ≤ d :=
    (by gcongr : ENNReal.ofReal a * μ {x | a ≤ ∑ j, x j ^ 2} ≤
      ENNReal.ofReal a * μ {x | ENNReal.ofReal a ≤ ENNReal.ofReal (∑ j, x j ^ 2)}).trans
      (hmk.trans hint.le)
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ha)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmain

/-- `‖B⁻¹ e₀‖² ≤ τ` has probability at most `τ` (residual of a Gaussian row is `χ²₁`). -/
lemma small_inv (k : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    GM k {B | (Matrix.of B).det ≠ 0 ∧ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ τ}
      ≤ ENNReal.ofReal τ := by
  rw [GM_fubini k _ (meas_small_set k τ)]
  have hsec : ∀ y : Fin k → Fin (k + 1) → ℝ, gam (k + 1) {b0 |
      (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) ∈ {B : Fin (k + 1) → Fin (k + 1) → ℝ |
        (Matrix.of B).det ≠ 0 ∧ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ τ}}
      ≤ ENNReal.ofReal τ := by
    intro y
    set H : Matrix (Fin k) (Fin (k + 1)) ℝ := Matrix.of y with hH
    by_cases hr : H.rank = k
    · have hlaw := GaussianMatrix.residual_law H hr
      set f := fun g : Fin (k + 1) → ℝ => g ⬝ᵥ g - (H *ᵥ g) ⬝ᵥ ((H * Hᵀ)⁻¹ *ᵥ (H *ᵥ g)) with hf
      have hfm : Measurable f := by
        simp only [hf, dotProduct, mulVec]
        fun_prop
      have hsub : {b0 | (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) ∈
          {B : Fin (k + 1) → Fin (k + 1) → ℝ | (Matrix.of B).det ≠ 0 ∧
            ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ τ}} ⊆ f ⁻¹' Set.Ici (1 / τ) := by
        intro b0 hb0
        simp only [Set.mem_ofPred_eq] at hb0
        obtain ⟨hdet, hle⟩ := hb0
        set B := Matrix.of (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) with hBdef
        have hpos := resv_sq_pos hdet
        rw [sq_inv_e0 hdet] at hle
        have h1 : 1 / τ ≤ resv B ⬝ᵥ resv B := by
          rw [one_div]; exact (inv_le_comm₀ hpos hτ).mp hle
        rw [resv_sq_eq hdet, hBdef, cons_zero_row, cons_rest] at h1
        exact h1
      have hchi := chi_markov (k + 1 - k) (1 / τ) (by positivity)
      have hval : ((k + 1 - k : ℕ) : ℝ) / (1 / τ) = τ := by
        rw [Nat.add_sub_cancel_left]; simp
      rw [hval] at hchi
      calc _ ≤ gam (k + 1) (f ⁻¹' Set.Ici (1 / τ)) := measure_mono hsub
        _ = ((gam (k + 1)).map f) (Set.Ici (1 / τ)) :=
            (Measure.map_apply hfm measurableSet_Ici).symm
        _ = (Measure.map (fun x : Fin (k + 1 - k) → ℝ => ∑ j, x j ^ 2)
              (Measure.pi fun _ : Fin (k + 1 - k) => gaussianReal 0 1)) (Set.Ici (1 / τ)) := by
            rw [← hlaw]; rfl
        _ = (Measure.pi fun _ : Fin (k + 1 - k) => gaussianReal 0 1)
              {x | 1 / τ ≤ ∑ j, x j ^ 2} := by
            rw [Measure.map_apply (by fun_prop) measurableSet_Ici]; rfl
        _ ≤ _ := hchi
    · have hempty : {b0 | (Fin.cons b0 y : Fin (k + 1) → Fin (k + 1) → ℝ) ∈
          {B : Fin (k + 1) → Fin (k + 1) → ℝ | (Matrix.of B).det ≠ 0 ∧
            ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ τ}} = ∅ := by
        ext b0
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hdet _
        apply hr
        have := rank_rest hdet
        rwa [cons_rest] at this
      rw [hempty, measure_empty]; exact zero_le
  calc _ ≤ ∫⁻ _y, ENNReal.ofReal τ ∂(Measure.pi fun _ : Fin k => gam (k + 1)) := lintegral_mono hsec
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma unit_scale {n : ℕ} (g : Fin n → ℝ) (hs : 0 < g ⬝ᵥ g) :
    ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g) ⬝ᵥ ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g) = 1 ∧
      g = Real.sqrt (g ⬝ᵥ g) • ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g) := by
  have hsq : 0 < Real.sqrt (g ⬝ᵥ g) := Real.sqrt_pos.mpr hs
  constructor
  · rw [dot_smul_smul, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  · rw [smul_smul, mul_inv_cancel₀ hsq.ne', one_smul]

lemma sq_inv_scale {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (hs : 0 < g ⬝ᵥ g) :
    (T *ᵥ g) ⬝ᵥ (T *ᵥ g) = (g ⬝ᵥ g) *
      ((T *ᵥ ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g)) ⬝ᵥ (T *ᵥ ((Real.sqrt (g ⬝ᵥ g))⁻¹ • g))) := by
  conv_lhs => rw [(unit_scale g hs).2]
  rw [mulVec_smul, dot_smul_smul, Real.sq_sqrt hs.le]

lemma meas_joint {k : ℕ} (P : ℝ → Prop) (hP : MeasurableSet {x : ℝ | P x}) :
    MeasurableSet {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
      (Matrix.of p.1).det ≠ 0 ∧ P (((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2))} := by
  refine ((measurable_det_of.comp measurable_fst) (measurableSet_singleton 0).compl).inter ?_
  exact (measurable_sq measurable_inv_mulVec) hP

lemma joint_upper (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ((GM k).prod (gam (k + 1))) {p | (Matrix.of p.1).det ≠ 0 ∧
        R ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)}
      ≤ gam (k + 1) {g | 4 * ((k + 1 : ℕ) : ℝ) ≤ g ⬝ᵥ g} +
        GM k {B | (Matrix.of B).det ≠ 0 ∧
          R / (4 * ((k + 1 : ℕ) : ℝ)) ≤ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0)} := by
  have hS := meas_joint (k := k) (fun x => R ≤ x) measurableSet_Ici
  rw [Measure.prod_apply_symm hS]
  set c := GM k {B | (Matrix.of B).det ≠ 0 ∧
    R / (4 * ((k + 1 : ℕ) : ℝ)) ≤ ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0)}
  set G := {g : Fin (k + 1) → ℝ | 4 * ((k + 1 : ℕ) : ℝ) ≤ g ⬝ᵥ g}
  have hG : MeasurableSet G := measurableSet_le measurable_const (measurable_sq measurable_id)
  have hK : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) := by positivity
  have hpt : ∀ g, GM k ((fun B => (B, g)) ⁻¹' {p : (Fin (k + 1) → Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → ℝ) | (Matrix.of p.1).det ≠ 0 ∧
        R ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)}) ≤
      G.indicator (fun _ => 1) g + c := by
    intro g
    by_cases hg : g ∈ G
    · rw [Set.indicator_of_mem hg]; exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hg, zero_add]
      have hg' : g ⬝ᵥ g < 4 * ((k + 1 : ℕ) : ℝ) := not_le.mp hg
      rcases (dot_self_nonneg g).lt_or_eq with hs | h0
      · obtain ⟨hu, -⟩ := unit_scale g hs
        set u := (Real.sqrt (g ⬝ᵥ g))⁻¹ • g
        have hsub : (fun B => (B, g)) ⁻¹' {p : (Fin (k + 1) → Fin (k + 1) → ℝ) ×
            (Fin (k + 1) → ℝ) | (Matrix.of p.1).det ≠ 0 ∧
              R ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} ⊆
            {B | (Matrix.of B)⁻¹ *ᵥ u ∈ {v : Fin (k + 1) → ℝ | R / (4 * ((k + 1 : ℕ) : ℝ)) ≤ v ⬝ᵥ v}} := by
          intro B hB
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hB ⊢
          obtain ⟨-, hle⟩ := hB
          rw [sq_inv_scale _ g hs] at hle
          have hX := dot_self_nonneg ((Matrix.of B)⁻¹ *ᵥ u)
          rw [div_le_iff₀ hK]
          nlinarith
        calc _ ≤ GM k {B | (Matrix.of B)⁻¹ *ᵥ u ∈
              {v : Fin (k + 1) → ℝ | R / (4 * ((k + 1 : ℕ) : ℝ)) ≤ v ⬝ᵥ v}} := measure_mono hsub
          _ = GM k {B | (Matrix.of B)⁻¹ *ᵥ e0 ∈
              {v : Fin (k + 1) → ℝ | R / (4 * ((k + 1 : ℕ) : ℝ)) ≤ v ⬝ᵥ v}} :=
            inv_rot u hu _ (measurableSet_le measurable_const (measurable_sq measurable_id))
          _ ≤ c := GM_le_det k _
      · have hg0 : g = 0 := dotProduct_self_eq_zero.mp h0.symm
        have : (fun B => (B, g)) ⁻¹' {p : (Fin (k + 1) → Fin (k + 1) → ℝ) ×
            (Fin (k + 1) → ℝ) | (Matrix.of p.1).det ≠ 0 ∧
              R ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} = ∅ := by
          ext B
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, hg0, mulVec_zero, dotProduct_zero]
          intro _; linarith
        rw [this, measure_empty]; exact zero_le
  calc _ ≤ ∫⁻ g, (G.indicator (fun _ => 1) g + c) ∂(gam (k + 1)) := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hG, one_mul,
        lintegral_const, measure_univ, mul_one]

lemma joint_lower (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ((GM k).prod (gam (k + 1))) {p | (Matrix.of p.1).det ≠ 0 ∧
        ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ≤ ρ}
      ≤ gam (k + 1) {g | g ⬝ᵥ g ≤ ((k + 1 : ℕ) : ℝ) / 4} +
        GM k {B | (Matrix.of B).det ≠ 0 ∧
          ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ 4 * ρ / ((k + 1 : ℕ) : ℝ)} := by
  have hS := meas_joint (k := k) (fun x => x ≤ ρ) measurableSet_Iic
  rw [Measure.prod_apply_symm hS]
  set c := GM k {B | (Matrix.of B).det ≠ 0 ∧
    ((Matrix.of B)⁻¹ *ᵥ e0) ⬝ᵥ ((Matrix.of B)⁻¹ *ᵥ e0) ≤ 4 * ρ / ((k + 1 : ℕ) : ℝ)}
  set G := {g : Fin (k + 1) → ℝ | g ⬝ᵥ g ≤ ((k + 1 : ℕ) : ℝ) / 4}
  have hG : MeasurableSet G := measurableSet_le (measurable_sq measurable_id) measurable_const
  have hK : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpt : ∀ g, GM k ((fun B => (B, g)) ⁻¹' {p : (Fin (k + 1) → Fin (k + 1) → ℝ) ×
      (Fin (k + 1) → ℝ) | (Matrix.of p.1).det ≠ 0 ∧
        ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ≤ ρ}) ≤
      G.indicator (fun _ => 1) g + c := by
    intro g
    by_cases hg : g ∈ G
    · rw [Set.indicator_of_mem hg]; exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hg, zero_add]
      have hg' : ((k + 1 : ℕ) : ℝ) / 4 < g ⬝ᵥ g := not_le.mp hg
      have hs : 0 < g ⬝ᵥ g := lt_trans (by positivity) hg'
      obtain ⟨hu, -⟩ := unit_scale g hs
      set u := (Real.sqrt (g ⬝ᵥ g))⁻¹ • g
      have hsub : (fun B => (B, g)) ⁻¹' {p : (Fin (k + 1) → Fin (k + 1) → ℝ) ×
          (Fin (k + 1) → ℝ) | (Matrix.of p.1).det ≠ 0 ∧
            ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ≤ ρ} ⊆
          {B | (Matrix.of B)⁻¹ *ᵥ u ∈ {v : Fin (k + 1) → ℝ | v ⬝ᵥ v ≤ 4 * ρ / ((k + 1 : ℕ) : ℝ)}} := by
        intro B hB
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hB ⊢
        obtain ⟨-, hle⟩ := hB
        rw [sq_inv_scale _ g hs] at hle
        have hX := dot_self_nonneg ((Matrix.of B)⁻¹ *ᵥ u)
        rw [le_div_iff₀ hK]
        nlinarith
      calc _ ≤ GM k {B | (Matrix.of B)⁻¹ *ᵥ u ∈
            {v : Fin (k + 1) → ℝ | v ⬝ᵥ v ≤ 4 * ρ / ((k + 1 : ℕ) : ℝ)}} := measure_mono hsub
        _ = GM k {B | (Matrix.of B)⁻¹ *ᵥ e0 ∈
            {v : Fin (k + 1) → ℝ | v ⬝ᵥ v ≤ 4 * ρ / ((k + 1 : ℕ) : ℝ)}} :=
          inv_rot u hu _ (measurableSet_le (measurable_sq measurable_id) measurable_const)
        _ ≤ c := GM_le_det k _
  calc _ ≤ ∫⁻ g, (G.indicator (fun _ => 1) g + c) ∂(gam (k + 1)) := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hG, one_mul,
        lintegral_const, measure_univ, mul_one]

lemma sq_sub_le {n : ℕ} (u v : Fin n → ℝ) : (u - v) ⬝ᵥ (u - v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have h := dot_self_nonneg (u + v)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  rw [dotProduct_comm v u] at h ⊢
  linarith

/-- Gaussian symmetrization: if `‖T y‖` is large for a unit `y`, then `‖T g‖` is large
with probability at least `3/8`. -/
lemma sym_bound {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) (hy : y ⬝ᵥ y = 1)
    (ε2 : ℝ) (hε : 0 < ε2) (hTy : 1 / ε2 < (T *ᵥ y) ⬝ᵥ (T *ᵥ y)) :
    ENNReal.ofReal (3 / 8) ≤ gam k {g | 1 / (16 * ε2) ≤ (T *ᵥ g) ⬝ᵥ (T *ᵥ g)} := by
  set F := {g : Fin k → ℝ | 1 / (16 * ε2) ≤ (T *ᵥ g) ⬝ᵥ (T *ᵥ g)}
  have hTm : Measurable (fun g : Fin k → ℝ => T *ᵥ g) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin T)).measurable
  have hF : MeasurableSet F := measurableSet_le measurable_const (measurable_sq hTm)
  have hhm : Measurable (fun g : Fin k → ℝ => hh y *ᵥ g) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (hh y))).measurable
  have hrefl : gam k ((fun g => hh y *ᵥ g) ⁻¹' F) = gam k F := by
    have h1 := gam_map_orth (hh y) (hh_orth y hy)
    rw [hh_transpose] at h1
    rw [← Measure.map_apply hhm hF, h1]
  set L := {g : Fin k → ℝ | (y ⬝ᵥ g) ^ 2 < 1 / 16}
  have hdm : Measurable (fun g : Fin k → ℝ => y ⬝ᵥ g) := by simp only [dotProduct]; fun_prop
  have hL : gam k L ≤ 1 / 4 := by
    have : gam k L = ((gam k).map (fun g => y ⬝ᵥ g)) {z : ℝ | z ^ 2 < 1 / 16} := by
      rw [Measure.map_apply hdm (measurableSet_lt (by fun_prop) measurable_const)]; rfl
    rw [this, gam_map_dot y hy]; exact gauss_small_ball
  have hcov : (Set.univ : Set (Fin k → ℝ)) ⊆ L ∪ (F ∪ (fun g => hh y *ᵥ g) ⁻¹' F) := by
    intro g _
    by_cases hg : (y ⬝ᵥ g) ^ 2 < 1 / 16
    · left; exact hg
    · right
      by_contra hc
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le, F] at hc
      obtain ⟨h1, h2⟩ := hc
      have hdiff : T *ᵥ g - T *ᵥ (hh y *ᵥ g) = (2 * (y ⬝ᵥ g)) • (T *ᵥ y) := by
        rw [hh_mulVec, mulVec_sub, mulVec_smul, sub_sub_cancel]
      have hle := sq_sub_le (T *ᵥ g) (T *ᵥ (hh y *ᵥ g))
      rw [hdiff, dot_smul_smul] at hle
      have hge : 1 / 16 ≤ (y ⬝ᵥ g) ^ 2 := not_lt.mp hg
      have hX : 1 / ε2 < (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := hTy
      have hc16 : 1 / (16 * ε2) = (1 / 16) * (1 / ε2) := by field_simp
      rw [hc16] at h1 h2
      have hXpos : 0 < 1 / ε2 := by positivity
      have : (1 / 16) * (1 / ε2) ≤ (y ⬝ᵥ g) ^ 2 * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)) := by
        calc (1 / 16) * (1 / ε2) ≤ (y ⬝ᵥ g) ^ 2 * (1 / ε2) :=
              mul_le_mul_of_nonneg_right hge hXpos.le
          _ ≤ _ := mul_le_mul_of_nonneg_left hX.le (sq_nonneg _)
      nlinarith
  have h1 : (1 : ℝ≥0∞) ≤ gam k L + (gam k F + gam k F) := by
    calc (1 : ℝ≥0∞) = gam k Set.univ := measure_univ.symm
      _ ≤ gam k (L ∪ (F ∪ (fun g => hh y *ᵥ g) ⁻¹' F)) := measure_mono hcov
      _ ≤ gam k L + gam k (F ∪ (fun g => hh y *ᵥ g) ⁻¹' F) := measure_union_le _ _
      _ ≤ gam k L + (gam k F + gam k ((fun g => hh y *ᵥ g) ⁻¹' F)) := by
          gcongr; exact measure_union_le _ _
      _ = _ := by rw [hrefl]
  have hfin : gam k F ≠ ⊤ := measure_ne_top _ _
  have hLfin : gam k L ≠ ⊤ := measure_ne_top _ _
  have hr : (1 : ℝ) ≤ (gam k L).toReal + ((gam k F).toReal + (gam k F).toReal) := by
    have := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_add hLfin (by finiteness), ENNReal.toReal_add hfin hfin,
      ENNReal.toReal_one] at this
  have hLr : (gam k L).toReal ≤ 1 / 4 := by
    have := ENNReal.toReal_mono (by norm_num) hL
    simpa using this
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  linarith

lemma meas_E (k : ℕ) (ε2 : ℝ) : MeasurableSet {B : Fin (k + 1) → Fin (k + 1) → ℝ |
    ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)} := by
  have : OpensMeasurableSpace (Fin (k + 1) → Fin (k + 1) → ℝ) := by
    have : BorelSpace (Fin (k + 1) → ℝ) := inferInstance
    exact inferInstance
  apply IsOpen.measurableSet
  have : {B : Fin (k + 1) → Fin (k + 1) → ℝ |
      ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)} =
      ⋃ x : Fin (k + 1) → ℝ, {B | (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)} := by
    ext B; simp
  rw [this]
  refine isOpen_iUnion (fun x => isOpen_lt ?_ continuous_const)
  simp only [dotProduct, mulVec, Matrix.of_apply]
  fun_prop

/-- Sankar–Spielman–Teng symmetrization: a small singular value of `B` forces `‖B⁻¹ g‖`
to be large for a Gaussian `g` with probability `≥ 3/8`. -/
lemma sst (k : ℕ) (ε2 : ℝ) (hε : 0 < ε2) :
    GM k {B | ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)} ≤
      ENNReal.ofReal (8 / 3) * ((GM k).prod (gam (k + 1))) {p | (Matrix.of p.1).det ≠ 0 ∧
        1 / (16 * ε2) ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} := by
  set E := {B : Fin (k + 1) → Fin (k + 1) → ℝ |
    ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)}
  set E' := {B : Fin (k + 1) → Fin (k + 1) → ℝ | (Matrix.of B).det ≠ 0 ∧ B ∈ E}
  have hE' : MeasurableSet E' :=
    (measurable_det_of (measurableSet_singleton 0).compl).inter (meas_E k ε2)
  have hS := meas_joint (k := k) (fun x => 1 / (16 * ε2) ≤ x) measurableSet_Ici
  have hmain : ENNReal.ofReal (3 / 8) * GM k E' ≤
      ((GM k).prod (gam (k + 1))) {p | (Matrix.of p.1).det ≠ 0 ∧
        1 / (16 * ε2) ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} := by
    rw [Measure.prod_apply hS, ← lintegral_indicator_const hE']
    apply lintegral_mono
    intro B
    by_cases hB : B ∈ E'
    · rw [Set.indicator_of_mem hB]
      obtain ⟨hdet, x, hx⟩ := hB
      obtain ⟨y, hy, hTy⟩ := sst_det hdet hε x hx
      refine le_trans (sym_bound _ y hy ε2 hε hTy) (measure_mono ?_)
      intro g hg
      exact ⟨hdet, hg⟩
    · rw [Set.indicator_of_notMem hB]; exact zero_le
  calc GM k E ≤ GM k E' := GM_le_det k E
    _ = ENNReal.ofReal (8 / 3) * (ENNReal.ofReal (3 / 8) * GM k E') := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := by gcongr

end MemOracleLB.Optimization.K2


open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.K2

noncomputable def Phi (m n : ℕ) (G : Fin m → Fin n → ℝ) : Fin m → E n :=
  fun i => (Real.sqrt n)⁻¹ • WithLp.toLp 2 (G i)

noncomputable def Psi (m n : ℕ) (A : Fin m → E n) : Fin m → Fin n → ℝ :=
  fun i j => Real.sqrt n * A i j

lemma measurable_Phi (m n : ℕ) : Measurable (Phi m n) := by
  unfold Phi; fun_prop

lemma measurable_Psi (m n : ℕ) : Measurable (Psi m n) := by
  unfold Psi; fun_prop

lemma Phi_Psi {m n : ℕ} (hn : 0 < n) (A : Fin m → E n) : Phi m n (Psi m n A) = A := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  funext i; ext j
  simp [Phi, Psi, hs]

lemma rowLaw_eq (m n : ℕ) :
    rowLaw m n = (GaussianMatrix.gaussianMatrix m n).map (Phi m n) := by
  have h1 : scaledGaussian n = (gam n).map (fun v => (Real.sqrt n)⁻¹ • WithLp.toLp 2 v) := by
    rw [scaledGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold rowLaw
  simp_rw [h1]
  rw [← Measure.pi_map_pi (fun i => by fun_prop)]
  rfl

def Bm {k : ℕ} (G : Fin (k + 1) → Fin (k + 2) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun i j => G i (Fin.castSucc j)

def av {k : ℕ} (G : Fin (k + 1) → Fin (k + 2) → ℝ) : Fin (k + 1) → ℝ :=
  fun i => G i (Fin.last (k + 1))

lemma split_mp (k : ℕ) : MeasurePreserving (fun G : Fin (k + 1) → Fin (k + 2) → ℝ => (Bm G, av G))
    (GaussianMatrix.gaussianMatrix (k + 1) (k + 2)) ((GM k).prod (gam (k + 1))) := by
  have h1 := measurePreserving_pi (fun _ : Fin (k + 1) => gam (k + 2))
    (fun _ : Fin (k + 1) => (gaussianReal 0 1).prod (gam (k + 1)))
    (f := fun _ => MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1)))
    (fun _ => measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => gaussianReal 0 1)
      (Fin.last (k + 1)))
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin (k + 1) → ℝ) (Fin (k + 1))
    (fun _ => gaussianReal 0 1) (fun _ => gam (k + 1))
  have h3 := Measure.measurePreserving_swap (μ := gam (k + 1)) (ν := GM k)
  have hc := h3.comp (h2.comp h1)
  have hfun : (fun G : Fin (k + 1) → Fin (k + 2) → ℝ => (Bm G, av G)) =
      Prod.swap ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin (k + 1) → ℝ) (Fin (k + 1))) ∘
        (fun G i => MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
          (G i)) := by
    funext G
    simp [MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.piFinSuccAbove,
      Equiv.arrowProdEquivProdArrow, Fin.insertNthEquiv]
    exact ⟨by funext i j; simp [Bm, Fin.init], by funext i; simp [av]⟩
  rw [hfun]
  exact hc

lemma inner_eq_sum {n : ℕ} (x y : E n) : ⟪x, y⟫ = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

lemma norm_sq_eq_sum {n : ℕ} (x : E n) : ‖x‖ ^ 2 = ∑ j, x j * x j := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma inner_Phi {k : ℕ} (G : Fin (k + 1) → Fin (k + 2) → ℝ) (i : Fin (k + 1)) (x : E (k + 2)) :
    ⟪Phi (k + 1) (k + 2) G i, x⟫ = (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹ *
      (∑ j : Fin (k + 1), Bm G i j * x (Fin.castSucc j) + av G i * x (Fin.last (k + 1))) := by
  rw [inner_eq_sum, Fin.sum_univ_castSucc]
  simp [Phi, Bm, av, Finset.mul_sum, mul_add, mul_assoc]

/-- Deterministic core: outside the bad events, the rescaled matrix is in the good set. -/
lemma good_of {k : ℕ} (C D C₀ : ℝ) (hC : 1 ≤ C) (hD : 0 < D) (hC0 : 2 * C ≤ C₀)
    (hC0D : 2 * D ≤ C₀ ^ 2) (G : Fin (k + 1) → Fin (k + 2) → ℝ)
    (h1 : ∀ i, G i ⬝ᵥ G i ≤ 4 * ((k + 2 : ℕ) : ℝ))
    (h2 : (Matrix.of (Bm G)).det ≠ 0)
    (h3 : ∀ x, 1 / (C ^ 2 * ((k + 1 : ℕ) : ℝ)) * (x ⬝ᵥ x) ≤
      (Matrix.of (Bm G) *ᵥ x) ⬝ᵥ (Matrix.of (Bm G) *ᵥ x))
    (h4 : ((Matrix.of (Bm G))⁻¹ *ᵥ av G) ⬝ᵥ ((Matrix.of (Bm G))⁻¹ *ᵥ av G) <
      C ^ 2 * ((k + 1 : ℕ) : ℝ))
    (h5 : ((k + 1 : ℕ) : ℝ) / D <
      ((Matrix.of (Bm G))⁻¹ *ᵥ av G) ⬝ᵥ ((Matrix.of (Bm G))⁻¹ *ᵥ av G)) :
    Phi (k + 1) (k + 2) G ∈ goodSet C₀ (k + 1) := by
  set n : ℝ := ((k + 2 : ℕ) : ℝ) with hn
  have hnpos : 0 < n := by positivity
  have hnm : ((k + 1 : ℕ) : ℝ) + 1 = n := by simp [hn]; ring
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hC0pos : 0 < C₀ := by linarith
  set B := Matrix.of (Bm G)
  set w := B⁻¹ *ᵥ av G with hw
  have hBw : B *ᵥ w = av G := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h2), one_mulVec]
  set s : E (k + 2) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (-w) 1) with hs
  have hs_cast : ∀ j : Fin (k + 1), s (Fin.castSucc j) = -w j := by
    intro j; simp [hs]
  have hs_last : s (Fin.last (k + 1)) = 1 := by simp [hs]
  refine ⟨?_, s, ?_, ?_, ?_, ?_, ?_⟩
  · -- row norms
    intro i
    have hsq : ‖Phi (k + 1) (k + 2) G i‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_eq_sum]
      have : ∑ j, (Phi (k + 1) (k + 2) G i) j * (Phi (k + 1) (k + 2) G i) j =
          (G i ⬝ᵥ G i) / n := by
        simp only [Phi, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, dotProduct]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show (Real.sqrt n)⁻¹ * G i j * ((Real.sqrt n)⁻¹ * G i j) =
          ((Real.sqrt n)⁻¹) ^ 2 * (G i j * G i j) by ring, inv_pow, Real.sq_sqrt hnpos.le]
        field_simp
      rw [this, div_le_iff₀ hnpos]
      have := h1 i
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq
  · -- orthogonality
    intro i
    rw [inner_Phi]
    simp only [hs_cast, hs_last, mul_neg, Finset.sum_neg_distrib, mul_one]
    have : ∑ j : Fin (k + 1), Bm G i j * w j = av G i := by
      have := congrFun hBw i
      simpa [mulVec, dotProduct, B] using this
    rw [this]; ring
  · -- last coordinate
    rw [inner_eq_sum]
    simp [eLast, Pi.single_apply, hs_last]
  · -- lower bound on ‖s‖
    have hss : ‖s‖ ^ 2 = w ⬝ᵥ w + 1 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_castSucc]
      simp only [hs_cast, hs_last, neg_mul_neg, mul_one, dotProduct]
    have hlow : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (C₀ * ‖s‖) ^ 2 := by
      rw [hnm, Real.sq_sqrt hnpos.le, mul_pow, hss]
      have hk : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have h5' : ((k + 1 : ℕ) : ℝ) ≤ D * (w ⬝ᵥ w) := by
        rw [div_lt_iff₀ hD] at h5; linarith
      have hn2 : n ≤ 2 * ((k + 1 : ℕ) : ℝ) := by rw [← hnm]; push_cast; linarith
      nlinarith [dot_self_nonneg w, sq_nonneg C₀]
    rw [div_le_iff₀ hC0pos, mul_comm]
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).mp hlow
  · -- upper bound on ‖s‖
    have hss : ‖s‖ ^ 2 = w ⬝ᵥ w + 1 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_castSucc]
      simp only [hs_cast, hs_last, neg_mul_neg, mul_one, dotProduct]
    have hup : ‖s‖ ^ 2 ≤ (C₀ * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      rw [hnm, mul_pow, Real.sq_sqrt hnpos.le, hss]
      have hk : (1:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ k + 1 := by omega
        exact_mod_cast this
      have hn1 : ((k + 1 : ℕ) : ℝ) ≤ n := by rw [← hnm]; linarith
      have hC2 : 4 * C ^ 2 ≤ C₀ ^ 2 := by nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hup
  · -- slab bound
    intro y hy
    set z := y - ⟪eLast (k + 1), y⟫ • s with hz
    have hey : ⟪eLast (k + 1), y⟫ = y (Fin.last (k + 1)) := by
      rw [inner_eq_sum]; simp [eLast, Pi.single_apply]
    have hzl : z (Fin.last (k + 1)) = 0 := by
      simp [hz, hey, hs_last]
    set z' : Fin (k + 1) → ℝ := fun j => z (Fin.castSucc j) with hz'
    have hAz : ∀ i, ⟪Phi (k + 1) (k + 2) G i, z⟫ = ⟪Phi (k + 1) (k + 2) G i, y⟫ := by
      intro i
      have h0 : ⟪Phi (k + 1) (k + 2) G i, s⟫ = 0 := by
        rw [inner_Phi]
        simp only [hs_cast, hs_last, mul_neg, Finset.sum_neg_distrib, mul_one]
        have : ∑ j : Fin (k + 1), Bm G i j * w j = av G i := by
          have := congrFun hBw i
          simpa [mulVec, dotProduct, B] using this
        rw [this]; ring
      rw [hz, inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero]
    have hBz : ∀ i, (B *ᵥ z') i = Real.sqrt n * ⟪Phi (k + 1) (k + 2) G i, y⟫ := by
      intro i
      rw [← hAz i, inner_Phi, hzl, mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hsn.ne',
        one_mul]
      simp [mulVec, dotProduct, B, hz']
    have hBz2 : (B *ᵥ z') ⬝ᵥ (B *ᵥ z') ≤ ((k + 1 : ℕ) : ℝ) * n := by
      have hle : ∀ i, (B *ᵥ z') i * (B *ᵥ z') i ≤ n := by
        intro i
        rw [hBz i]
        have h := hy i
        have habs : (⟪Phi (k + 1) (k + 2) G i, y⟫) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]; exact h
        calc Real.sqrt n * ⟪Phi (k + 1) (k + 2) G i, y⟫ * (Real.sqrt n * ⟪Phi (k + 1) (k + 2) G i, y⟫)
            = n * (⟪Phi (k + 1) (k + 2) G i, y⟫) ^ 2 := by
              rw [show Real.sqrt n * ⟪Phi (k + 1) (k + 2) G i, y⟫ *
                (Real.sqrt n * ⟪Phi (k + 1) (k + 2) G i, y⟫) = (Real.sqrt n) ^ 2 *
                (⟪Phi (k + 1) (k + 2) G i, y⟫) ^ 2 by ring, Real.sq_sqrt hnpos.le]
          _ ≤ n * 1 := mul_le_mul_of_nonneg_left habs hnpos.le
          _ = n := mul_one n
      calc (B *ᵥ z') ⬝ᵥ (B *ᵥ z') = ∑ i, (B *ᵥ z') i * (B *ᵥ z') i := rfl
        _ ≤ ∑ _i : Fin (k + 1), n := Finset.sum_le_sum (fun i _ => hle i)
        _ = ((k + 1 : ℕ) : ℝ) * n := by simp
    have hz'sq : z' ⬝ᵥ z' ≤ C ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * n := by
      have h := h3 z'
      have hk : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hCk : 0 < C ^ 2 * ((k + 1 : ℕ) : ℝ) := by positivity
      have := h.trans hBz2
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCk] at this
      nlinarith
    have hznorm : ‖z‖ ^ 2 = z' ⬝ᵥ z' := by
      rw [norm_sq_eq_sum, Fin.sum_univ_castSucc, hzl, mul_zero, add_zero]
      rfl
    rw [hnm, rpow_three_halves hnpos]
    have hfin : ‖z‖ ^ 2 ≤ (C₀ * (n * Real.sqrt n)) ^ 2 := by
      rw [hznorm, mul_pow, mul_pow, Real.sq_sqrt hnpos.le]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := by rw [← hnm]; linarith
      have hk0 : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hC2 : C ^ 2 ≤ C₀ ^ 2 := by nlinarith
      have hkk : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ n ^ 2 := by nlinarith
      calc z' ⬝ᵥ z' ≤ C ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * n := hz'sq
        _ ≤ C₀ ^ 2 * n ^ 2 * n := by gcongr
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hfin

lemma Psi_Phi {m n : ℕ} (hn : 0 < n) (G : Fin m → Fin n → ℝ) : Psi m n (Phi m n G) = G := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  funext i j
  simp [Phi, Psi, hs]


/-- The bad events, in coordinates. -/
def Tset (k : ℕ) : Set ((Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) :=
  {p | (Matrix.of p.1).det = 0} ∪
  {p | ∃ x, (Matrix.of p.1 *ᵥ x) ⬝ᵥ (Matrix.of p.1 *ᵥ x) <
      1 / (((2:ℝ)^21) ^ 2 * ((k + 1 : ℕ) : ℝ)) * (x ⬝ᵥ x)} ∪
  {p | (Matrix.of p.1).det ≠ 0 ∧
      ((2:ℝ)^21) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} ∪
  {p | (Matrix.of p.1).det ≠ 0 ∧
      ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ≤ ((k + 1 : ℕ) : ℝ) / (2:ℝ)^18}

def Bad (k : ℕ) : Set (Fin (k + 1) → Fin (k + 2) → ℝ) :=
  {G | ∃ i, 4 * ((k + 2 : ℕ) : ℝ) < G i ⬝ᵥ G i} ∪
  (fun G : Fin (k + 1) → Fin (k + 2) → ℝ => (Bm G, av G)) ⁻¹' Tset k

lemma measurable_split (k : ℕ) :
    Measurable (fun G : Fin (k + 1) → Fin (k + 2) → ℝ => (Bm G, av G)) := (split_mp k).measurable

lemma meas_Bad (k : ℕ) : MeasurableSet (Bad k) := by
  refine MeasurableSet.union ?_ ?_
  · have : {G : Fin (k + 1) → Fin (k + 2) → ℝ | ∃ i, 4 * ((k + 2 : ℕ) : ℝ) < G i ⬝ᵥ G i} =
        ⋃ i, {G | 4 * ((k + 2 : ℕ) : ℝ) < G i ⬝ᵥ G i} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const
      (measurable_sq (measurable_pi_apply i)))
  · refine measurable_split k ?_
    refine ((MeasurableSet.union ?_ ?_).union ?_).union ?_
    · exact (measurable_det_of.comp measurable_fst) (measurableSet_singleton 0)
    · exact measurable_fst (meas_E k _)
    · exact meas_joint (k := k) (fun x => ((2:ℝ)^21) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ x) measurableSet_Ici
    · exact meas_joint (k := k) (fun x => x ≤ ((k + 1 : ℕ) : ℝ) / (2:ℝ)^18) measurableSet_Iic

lemma prod_fst_set (k : ℕ) (X : Set (Fin (k + 1) → Fin (k + 1) → ℝ)) :
    ((GM k).prod (gam (k + 1))) {p | p.1 ∈ X} = GM k X := by
  have : {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | p.1 ∈ X} = X ×ˢ Set.univ := by
    ext; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]


set_option maxRecDepth 100000 in
lemma bad_bound (k : ℕ) (hk : 1048575 ≤ k + 1) :
    GaussianMatrix.gaussianMatrix (k + 1) (k + 2) (Bad k) ≤ ENNReal.ofReal (1 / 16384) := by
  set M : ℝ := ((k + 1 : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by positivity
  have hM1 : (1048575 : ℝ) ≤ M := by rw [hM]; exact_mod_cast hk
  have hu0 : 0 ≤ Real.exp (-(M / 24)) := (Real.exp_pos _).le
  -- the exponential terms are negligible
  have huM : Real.exp (-(M / 24)) * M ≤ 1 / 10 ^ 6 := by
    have hx := Real.pow_div_factorial_le_exp (x := M / 24) (by positivity) 3
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at hx
    have hbig : 10 ^ 6 * M ≤ (M / 24) ^ 3 / 6 := by
      have h2 : (82944 * 10 ^ 6 : ℝ) ≤ M * M := by
        have := mul_le_mul hM1 hM1 (by norm_num) hMpos.le
        linarith
      have : (M / 24) ^ 3 / 6 = M * (M * M) / 82944 := by ring
      rw [this, le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left h2 hMpos.le
      linarith
    have hexp : 10 ^ 6 * M ≤ Real.exp (M / 24) := hbig.trans hx
    rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hu' : Real.exp (-(((k + 2 : ℕ) : ℝ) / 24)) ≤ Real.exp (-(M / 24)) := by
    apply Real.exp_le_exp.mpr
    have : M ≤ ((k + 2 : ℕ) : ℝ) := by rw [hM]; push_cast; linarith
    linarith
  have hse : Real.sqrt (Real.exp 1) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  -- S1: row norms
  have e1 : GaussianMatrix.gaussianMatrix (k + 1) (k + 2)
      {G | ∃ i, 4 * ((k + 2 : ℕ) : ℝ) < G i ⬝ᵥ G i} ≤
      ENNReal.ofReal (M * (2 * Real.exp (-(((k + 2 : ℕ) : ℝ) / 24)))) := by
    have hU : {G : Fin (k + 1) → Fin (k + 2) → ℝ | ∃ i, 4 * ((k + 2 : ℕ) : ℝ) < G i ⬝ᵥ G i} =
        ⋃ i, Function.eval i ⁻¹' {g : Fin (k + 2) → ℝ | 4 * ((k + 2 : ℕ) : ℝ) < g ⬝ᵥ g} := by
      ext; simp
    rw [hU]
    calc _ ≤ ∑ i, GaussianMatrix.gaussianMatrix (k + 1) (k + 2)
          (Function.eval i ⁻¹' {g : Fin (k + 2) → ℝ | 4 * ((k + 2 : ℕ) : ℝ) < g ⬝ᵥ g}) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin (k + 1), gam (k + 2) {g : Fin (k + 2) → ℝ | 4 * ((k + 2 : ℕ) : ℝ) < g ⬝ᵥ g} := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact (measurePreserving_eval (fun _ : Fin (k + 1) => gam (k + 2)) i).measure_preimage
            (measurableSet_lt measurable_const (measurable_sq measurable_id)).nullMeasurableSet
      _ ≤ ∑ _i : Fin (k + 1), ENNReal.ofReal (2 * Real.exp (-(((k + 2 : ℕ) : ℝ) / 24))) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine le_trans (measure_mono ?_) (chi_upper (k + 2) (by omega))
          intro g hg; simp only [Set.mem_ofPred_eq] at hg ⊢; exact le_of_lt hg
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  -- split part
  have hT : ((GM k).prod (gam (k + 1))) (Tset k) ≤
      ENNReal.ofReal (0 + (8 / 3) * (2 * Real.exp (-(M / 24)) + Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 8)) +
        (2 * Real.exp (-(M / 24)) + Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 2)) + (2 * Real.exp (-(M / 24)) + 4 / (2:ℝ)^18)) := by
    have hCpos : 0 < (2:ℝ)^21 := by norm_num
    have hDpos : 0 < (2:ℝ)^18 := by norm_num
    set ε2 : ℝ := 1 / (((2:ℝ)^21) ^ 2 * M) with hε2
    have hε : 0 < ε2 := by positivity
    have c1 : ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
        (Matrix.of p.1).det = 0} = ENNReal.ofReal 0 := by
      rw [show ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | (Matrix.of p.1).det = 0} = GM k {B | (Matrix.of B).det = 0} from prod_fst_set k {B | (Matrix.of B).det = 0}, GM_det_zero, ENNReal.ofReal_zero]
    have hchiU : gam (k + 1) {g | 4 * M ≤ g ⬝ᵥ g} ≤ ENNReal.ofReal (2 * Real.exp (-(M / 24))) := chi_upper (k + 1) (by omega)
    have hchiL : gam (k + 1) {g | g ⬝ᵥ g ≤ M / 4} ≤ ENNReal.ofReal (2 * Real.exp (-(M / 24))) := chi_lower (k + 1) (by omega)
    have c2 : ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
        ∃ x, (Matrix.of p.1 *ᵥ x) ⬝ᵥ (Matrix.of p.1 *ᵥ x) < ε2 * (x ⬝ᵥ x)} ≤
        ENNReal.ofReal ((8 / 3) * (2 * Real.exp (-(M / 24)) + Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 8))) := by
      rw [show ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) | ∃ x, (Matrix.of p.1 *ᵥ x) ⬝ᵥ (Matrix.of p.1 *ᵥ x) < ε2 * (x ⬝ᵥ x)} = GM k {B | ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)} from prod_fst_set k {B | ∃ x, (Matrix.of B *ᵥ x) ⬝ᵥ (Matrix.of B *ᵥ x) < ε2 * (x ⬝ᵥ x)}]
      refine (sst k ε2 hε).trans ?_
      have hR : 0 < 1 / (16 * ε2) := by positivity
      have hju := joint_upper k (1 / (16 * ε2)) hR
      have hval : 1 / (16 * ε2) / (4 * M) = ((2:ℝ)^21 / 8) ^ 2 := by
        rw [hε2]; field_simp; ring
      rw [hval] at hju
      have hbig := big_inv k ((2:ℝ)^21 / 8) (by norm_num)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      exact hju.trans (add_le_add hchiU hbig)
    have c3 : ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
        (Matrix.of p.1).det ≠ 0 ∧
        ((2:ℝ)^21) ^ 2 * M ≤ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2)} ≤
        ENNReal.ofReal (2 * Real.exp (-(M / 24)) + Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 2)) := by
      have hju := joint_upper k (((2:ℝ)^21) ^ 2 * M) (by positivity)
      have hval : ((2:ℝ)^21) ^ 2 * M / (4 * M) = ((2:ℝ)^21 / 2) ^ 2 := by field_simp; ring
      rw [hval] at hju
      have hbig := big_inv k ((2:ℝ)^21 / 2) (by norm_num)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact hju.trans (add_le_add hchiU hbig)
    have c4 : ((GM k).prod (gam (k + 1))) {p : (Fin (k + 1) → Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
        (Matrix.of p.1).det ≠ 0 ∧
        ((Matrix.of p.1)⁻¹ *ᵥ p.2) ⬝ᵥ ((Matrix.of p.1)⁻¹ *ᵥ p.2) ≤ M / (2:ℝ)^18} ≤
        ENNReal.ofReal (2 * Real.exp (-(M / 24)) + 4 / (2:ℝ)^18) := by
      have hjl := joint_lower k (M / (2:ℝ)^18) (by positivity)
      have hval : 4 * (M / (2:ℝ)^18) / M = 4 / (2:ℝ)^18 := by field_simp
      rw [hval] at hjl
      have hsm := small_inv k (4 / (2:ℝ)^18) (by positivity)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact hjl.trans (add_le_add hchiL hsm)
    unfold Tset
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add c1.le c2
  have hsplit : GaussianMatrix.gaussianMatrix (k + 1) (k + 2)
      ((fun G : Fin (k + 1) → Fin (k + 2) → ℝ => (Bm G, av G)) ⁻¹' Tset k) ≤
      ((GM k).prod (gam (k + 1))) (Tset k) := (split_mp k).measure_preimage_le _
  unfold Bad
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add e1 (hsplit.trans hT)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : M * (2 * Real.exp (-(((k + 2 : ℕ) : ℝ) / 24))) ≤ 2 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left hu' hMpos.le
    have h' : M * Real.exp (-(M / 24)) ≤ 1 / 10 ^ 6 := by rw [mul_comm]; exact huM
    have : M * (2 * Real.exp (-(((k + 2 : ℕ) : ℝ) / 24))) =
        2 * (M * Real.exp (-(((k + 2 : ℕ) : ℝ) / 24))) := by ring
    rw [this]; linarith
  have hu1 : Real.exp (-(M / 24)) ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ M by linarith) hu0
    linarith
  have hC1 : Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 8) ≤ 16 / 2097152 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num; linarith
  have hC2 : Real.sqrt (Real.exp 1) / ((2:ℝ)^21 / 2) ≤ 4 / 2097152 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num; linarith
  have hD : (4:ℝ) / (2:ℝ)^18 = 4 / 262144 := by norm_num
  rw [hD]
  linarith

theorem good_event_main : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 →
    rowLaw m (m + 1) (goodSet C₀ m)ᶜ ≤ (2 : ℝ≥0∞) ^ (-14 : ℤ) := by
  refine ⟨2 ^ 22, by norm_num, 2 ^ 20, by norm_num, ?_⟩
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1048575 ≤ k + 1 := by norm_num at hm; omega
  have hsub : (goodSet (2 ^ 22) (k + 1))ᶜ ⊆ Psi (k + 1) (k + 2) ⁻¹' Bad k := by
    intro A hA
    by_contra hB
    apply hA
    rw [← Phi_Psi (by omega) A]
    simp only [Set.mem_preimage, Bad, Tset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_exists, not_lt, not_and, not_le] at hB
    obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := hB
    refine good_of ((2:ℝ)^21) ((2:ℝ)^18) (2 ^ 22) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Psi (k + 1) (k + 2) A) h1 h2 h3
      (h4 h2) ?_
    exact h5 h2
  have h2pow : (2 : ℝ≥0∞) ^ (-14 : ℤ) = ENNReal.ofReal (1 / 16384) := by
    rw [ENNReal.zpow_neg, show (14 : ℤ) = ((14 : ℕ) : ℤ) by rfl, zpow_natCast, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  calc rowLaw (k + 1) (k + 1 + 1) (goodSet (2 ^ 22) (k + 1))ᶜ
      ≤ rowLaw (k + 1) (k + 2) (Psi (k + 1) (k + 2) ⁻¹' Bad k) := measure_mono hsub
    _ = GaussianMatrix.gaussianMatrix (k + 1) (k + 2)
          (Phi (k + 1) (k + 2) ⁻¹' (Psi (k + 1) (k + 2) ⁻¹' Bad k)) := by
        rw [rowLaw_eq, Measure.map_apply (measurable_Phi _ _) (measurable_Psi _ _ (meas_Bad k))]
    _ = GaussianMatrix.gaussianMatrix (k + 1) (k + 2) (Bad k) := by
        congr 1; ext G; simp [Psi_Phi (show 0 < k + 2 by omega)]
    _ ≤ ENNReal.ofReal (1 / 16384) := bad_bound k hk
    _ = _ := h2pow.symm

end MemOracleLB.Optimization.K2


open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open MemOracleLB.Optimization

theorem solution : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 →
    rowLaw m (m + 1)
      (goodSet C₀ m)ᶜ ≤ (2 : ℝ≥0∞) ^ (-14 : ℤ) :=
  MemOracleLB.Optimization.K2.good_event_main
