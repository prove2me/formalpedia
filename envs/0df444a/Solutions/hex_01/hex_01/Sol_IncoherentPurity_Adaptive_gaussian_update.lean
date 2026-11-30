-- Prove2me | solution 1 for IncoherentPurity.Adaptive.gaussian_update
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:13:20.097455+00:00
-- url     : https://prove2.me/submissions/b1317ac3-dfbc-4ca7-ac57-fa3084745863

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

lemma aux_gu_k_nonneg {D : ℕ} (a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) :
    0 ≤ dot a (C *ᵥ a) := by
  simpa [dot, dotProduct] using hC.dotProduct_mulVec_nonneg a

lemma aux_gu_symm {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (u v : Fin D → ℝ) :
    u ⬝ᵥ C *ᵥ v = v ⬝ᵥ C *ᵥ u := by
  have h : Cᵀ = C := by simpa using hC.isHermitian.eq
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h]

lemma aux_gu_updateCov_eq {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) :
    updateCov C a = C - vecMulVec (updateB C a) (updateB C a) := by
  ext i j; simp [updateCov, vecMulVec]

lemma aux_gu_updateCov_psd {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) (hC : C.PosSemidef) :
    (updateCov C a).PosSemidef := by
  have hk := aux_gu_k_nonneg a C hC
  set k := dot a (C *ᵥ a) with hkdef
  have hs : 0 < 1 + k := by linarith
  rw [aux_gu_updateCov_eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · have := (posSemidef_vecMulVec_self_star (updateB C a)).isHermitian
    simp only [star_trivial] at this
    exact hC.isHermitian.sub this
  intro x
  simp only [star_trivial]
  set w := x ⬝ᵥ C *ᵥ a with hw
  have hxb : x ⬝ᵥ updateB C a = w / Real.sqrt (1 + k) := by
    simp [updateB, hkdef, dotProduct_smul, hw, div_eq_inv_mul]
  have hq : x ⬝ᵥ (C - vecMulVec (updateB C a) (updateB C a)) *ᵥ x
      = x ⬝ᵥ C *ᵥ x - (x ⬝ᵥ updateB C a) ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op,
      dotProduct_comm (updateB C a) x]
    ring
  rw [hq, hxb, div_pow, Real.sq_sqrt hs.le]
  have h0 := hC.dotProduct_mulVec_nonneg (x + (-(w / (1 + k))) • a)
  simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0
  rw [aux_gu_symm C hC a x, ← hw] at h0
  have hk' : a ⬝ᵥ C *ᵥ a = k := rfl
  rw [hk'] at h0
  have hxx := hC.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hxx
  set q := x ⬝ᵥ C *ᵥ x
  rw [sub_nonneg, div_le_iff₀ hs]
  field_simp at h0
  nlinarith [sq_nonneg w, sq_nonneg (w * k)]

open Complex in
lemma aux_gu_quad (k : ℝ) (hk : 0 ≤ k) (c d : ℂ) :
    ∫ s, cexp (-((k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d) ∂gaussianReal 0 1
      = ((Real.sqrt (1 + k))⁻¹ : ℂ) * cexp (d + c ^ 2 / (2 * (1 + k))) := by
  have hs : 0 < 1 + k := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ s : ℝ, gaussianPDFReal 0 1 s • cexp (-((k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d)
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * cexp (-((1 + k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d) := by
    intro s
    rw [gaussianPDFReal, Complex.real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [mul_one]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_cexp_quadratic (by simp; linarith)]
  have h2 : ((Real.pi : ℂ) / -(-((1 + k : ℂ) / 2))) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi / (1 + k)) : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  rw [h2, Real.sqrt_div' _ hs.le, ← mul_assoc]
  congr 1
  · have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    push_cast
    field_simp
  · congr 1
    field_simp
    ring

lemma aux_gu_inner {D : ℕ} (x u : EuclideanSpace ℝ (Fin D)) : inner ℝ x u = u.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp

open Complex in
lemma aux_gu_lhs {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ)
    (t : EuclideanSpace ℝ (Fin D)) :
    charFun ((multivariateGaussian (WithLp.toLp 2 m) C).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))) t
    = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ s, cexp (-(((a ⬝ᵥ C *ᵥ a : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2
        + ((((y - a ⬝ᵥ m : ℝ) : ℂ) * I + ((a ⬝ᵥ C *ᵥ t.ofLp : ℝ) : ℂ))) * s
        + ((((m ⬝ᵥ t.ofLp : ℝ) : ℂ) * I - ((t.ofLp ⬝ᵥ C *ᵥ t.ofLp : ℝ) : ℂ) / 2)))
        ∂gaussianReal 0 1 := by
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin D) => gaussianPDFReal (dot a x.ofLp) 1 y) := by
    unfold gaussianPDFReal dot; fun_prop
  rw [charFun_apply]
  change ∫ x, _ ∂G.withDensity (fun x => ((Real.toNNReal (gaussianPDFReal (dot a x.ofLp) 1 y)) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  -- Fourier representation of the likelihood
  have hrep : ∀ x : EuclideanSpace ℝ (Fin D),
      (Real.toNNReal (gaussianPDFReal (dot a x.ofLp) 1 y)) • cexp (((inner ℝ x t : ℝ) : ℂ) * I)
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ s, cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I) ∂gaussianReal 0 1 := by
    intro x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), Complex.real_smul]
    have h1 := charFun_gaussianReal (μ := 0) (v := 1) (y - dot a x.ofLp)
    rw [charFun_apply_real] at h1
    have h2 : ∫ s, cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I) ∂gaussianReal 0 1
        = (∫ s, cexp (((y - dot a x.ofLp : ℝ) : ℂ) * s * I) ∂gaussianReal 0 1)
          * cexp (((inner ℝ x t : ℝ) : ℂ) * I) := by
      rw [← integral_mul_const]
      congr 1; funext s
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2, h1, gaussianPDFReal]
    push_cast
    simp only [mul_zero, zero_mul, mul_one]
    rw [← mul_assoc]
    congr 2
    · congr 1; ring
  simp_rw [hrep]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · congr 1; funext s
    have h3 : ∀ x : EuclideanSpace ℝ (Fin D),
        cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I)
        = cexp (((y * s : ℝ) : ℂ) * I) *
          cexp (((inner ℝ x (t - s • WithLp.toLp 2 a) : ℝ) : ℂ) * I) := by
      intro x
      rw [← Complex.exp_add]; congr 1
      rw [aux_gu_inner, aux_gu_inner]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have : dot a x.ofLp = a ⬝ᵥ x.ofLp := rfl
      rw [this]; push_cast; ring
    simp_rw [h3]
    rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hC, ← Complex.exp_add]
    congr 1
    rw [aux_gu_inner]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_sub, dotProduct_smul, mulVec_sub, mulVec_smul]
    rw [aux_gu_symm C hC t.ofLp a, dotProduct_comm m t.ofLp, dotProduct_comm m a]
    push_cast; ring
  · apply Integrable.of_bound (C := 1)
    · apply Continuous.aestronglyMeasurable
      unfold dot; fun_prop
    · refine ae_of_all _ (fun p => ?_)
      exact (Complex.norm_exp_ofReal_mul_I _).le

open Complex in
lemma aux_gu_alg (k e β tm Q : ℝ) (hk : 0 ≤ k) :
    ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (((Real.sqrt (1 + k)) : ℂ)⁻¹ *
      cexp ((tm : ℂ) * I - (Q : ℂ) / 2 + ((e : ℂ) * I + (β : ℂ)) ^ 2 / (2 * (1 + (k : ℂ)))))
    = ((Real.sqrt (2 * Real.pi * (1 + k)))⁻¹ * Real.exp (-e ^ 2 / (2 * (1 + k)))) •
      cexp (((tm + e / Real.sqrt (1 + k) * (1 / Real.sqrt (1 + k) * β) : ℝ) : ℂ) * I -
        ((Q - 1 / Real.sqrt (1 + k) * β * (1 / Real.sqrt (1 + k) * β) : ℝ) : ℂ) / 2) := by
  have hs : 0 < 1 + k := by linarith
  have hr : 0 < Real.sqrt (1 + k) := Real.sqrt_pos.mpr hs
  have hr2 : ((Real.sqrt (1 + k) : ℝ) : ℂ) ^ 2 = 1 + (k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]; push_cast; ring
  have hr0 : ((Real.sqrt (1 + k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Real.sqrt_mul' _ hs.le, Complex.real_smul]
  push_cast
  rw [← hr2, mul_assoc, ← Complex.exp_add, mul_inv, mul_assoc]
  congr 2
  congr 1
  linear_combination ((e : ℂ) ^ 2 / (2 * ((Real.sqrt (1 + k) : ℝ) : ℂ) ^ 2)) * I_sq

open Complex in
lemma aux_gu_core {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ) :
    (multivariateGaussian (WithLp.toLp 2 m) C).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))
    = ENNReal.ofReal (gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y) •
      multivariateGaussian (WithLp.toLp 2 (updateMean m C a y)) (updateCov C a) := by
  have hk := aux_gu_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin D) => gaussianPDFReal (dot a x.ofLp) 1 y) := by
    unfold gaussianPDFReal dot; fun_prop
  have : IsFiniteMeasure (G.withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))) := by
    refine isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hfm.aestronglyMeasurable
      (Real.sqrt (2 * Real.pi * 1))⁻¹ (ae_of_all _ (fun x => ?_))).2
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  have : IsFiniteMeasure (ENNReal.ofReal (gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y) •
      multivariateGaussian (WithLp.toLp 2 (updateMean m C a y)) (updateCov C a)) := by
    constructor
    simp [ENNReal.ofReal_lt_top]
  apply Measure.ext_of_charFun
  funext t
  rw [aux_gu_lhs m a C hC y t, aux_gu_quad (a ⬝ᵥ C *ᵥ a) hk, charFun_apply, integral_smul_measure,
    ← charFun_apply, charFun_multivariateGaussian (aux_gu_updateCov_psd C a hC),
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), aux_gu_inner, WithLp.ofLp_toLp,
    aux_gu_updateCov_eq]
  have hdot : ∀ u v : Vec D, dot u v = u ⬝ᵥ v := fun _ _ => rfl
  simp only [updateMean, innovation, updateB, gaussianPDFReal, hdot, add_dotProduct, smul_dotProduct,
    sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm (C *ᵥ a) t.ofLp, aux_gu_symm C hC t.ofLp a, Real.coe_toNNReal (1 + a ⬝ᵥ C *ᵥ a) hs.le]
  exact aux_gu_alg _ _ _ _ _ hk

lemma aux_gu_part2 {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ) :
    bayesPosterior m C a y = gaussianVector (updateMean m C a y) (updateCov C a) := by
  have hk := aux_gu_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  unfold bayesPosterior gaussianVector
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by fun_prop
  have hf : Measurable (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y)) := by
    unfold gaussianPDFReal dot; fun_prop
  have hmap : (G.map (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i)).withDensity
      (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y))
      = (G.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))).map
        (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by
    ext s hs'
    rw [withDensity_apply _ hs', Measure.map_apply hg hs', withDensity_apply _ (hg hs'),
      setLIntegral_map hs' hf hg]
  rw [hmap, aux_gu_core m a C hC y, Measure.map_smul, smul_smul]
  have hp : 0 < gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y :=
    gaussianPDFReal_pos _ _ _ (by simpa using hs)
  rw [one_div, ENNReal.inv_mul_cancel (by simpa using hp) ENNReal.ofReal_ne_top, one_smul]

lemma aux_gu_part1 {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) :
    (responseLaw m C a).map (innovation m C a) = gaussianReal 0 1 := by
  have hk := aux_gu_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  have h1 : innovation m C a = (fun y => y / Real.sqrt (1 + dot a (C *ᵥ a))) ∘ (fun y => y - dot a m) := by
    funext y; rfl
  rw [responseLaw, h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const, sub_self, zero_div]
  congr 1
  ext
  simp [Real.sq_sqrt hs.le, Real.coe_toNNReal _ hs.le, hs.ne']

lemma aux_gu_part3 {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) :
    (C - updateCov C a).PosSemidef := by
  have : C - updateCov C a = vecMulVec (updateB C a) (star (updateB C a)) := by
    ext i j; simp [updateCov, vecMulVec]
  rw [this]; exact posSemidef_vecMulVec_self_star _

theorem solution {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) :
  (responseLaw m C a).map (innovation m C a) = gaussianReal 0 1 ∧
  (∀ᵐ y ∂responseLaw m C a, bayesPosterior m C a y =
    gaussianVector (updateMean m C a y) (updateCov C a)) ∧
  (C - updateCov C a).PosSemidef :=
  ⟨aux_gu_part1 m a C hC, ae_of_all _ (aux_gu_part2 m a C hC), aux_gu_part3 C a⟩
