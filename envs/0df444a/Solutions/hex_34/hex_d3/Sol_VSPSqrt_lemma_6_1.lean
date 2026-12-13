-- Prove2me | solution 1 for VSPSqrt.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:19:25.090364+00:00
-- url     : https://prove2.me/submissions/e68babcd-5cd0-4443-8024-4393fa881b1a

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace VSPSqrt.L61Aux

/-- The standard Gaussian measure on `Fin n → ℝ` (product of `N(0,1)`). -/
noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance instProbγn (n : ℕ) : IsProbabilityMeasure (γn n) := by
  unfold γn; infer_instance

instance instProbSlotLaw {r : ℕ} (N : Fin r → ℕ) : IsProbabilityMeasure (slotLaw N) := by
  unfold slotLaw gaussVec; infer_instance

/-- Partial derivative `∂_i f(x)` (zero where `f` is not differentiable). -/
noncomputable def pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Lipschitz with a polynomially growing local constant. -/
def PolyLip {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) (C : ℝ) (k : ℕ) : Prop :=
  ∀ x y, |f x - f y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖

/-- The entropy functional `Ent_μ(F) = ∫ F log F - (∫ F) log (∫ F)`. -/
noncomputable def ent {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℝ) : ℝ :=
  ∫ x, F x * Real.log (F x) ∂μ - (∫ x, F x ∂μ) * Real.log (∫ x, F x ∂μ)

/-! ## Interfaces (P1: Gaussian toolbox on `Fin n → ℝ`) -/

lemma p1_γn_eq (n : ℕ) : γn n =
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (EuclideanSpace.equiv (Fin n) ℝ) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (⇑(EuclideanSpace.equiv (Fin n) ℝ) ∘ WithLp.toLp 2) = id := by
    funext x; rfl
  rw [this, Measure.map_id]

instance p1_isGaussian_γn (n : ℕ) : IsGaussian (γn n) := by
  rw [p1_γn_eq]; infer_instance

theorem integrable_poly (n k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x‖) ^ k) (γn n) := by
  have h1 : MemLp (id : (Fin n → ℝ) → (Fin n → ℝ)) k (γn n) :=
    IsGaussian.memLp_id _ _ (by simp)
  have h2 : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) k (γn n) := memLp_const _
  have h3 : MemLp (fun x : Fin n → ℝ => 1 + ‖x‖) k (γn n) := h2.add h1.norm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have := h3.integrable_norm_rpow (by simp; omega) (by simp)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

open Complex in
lemma p1_stdGaussian_complex :
    (stdGaussian ℂ).map measurableEquivRealProd = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have : (⇑measurableEquivRealProd ∘ fun x : Fin 2 → ℝ => ∑ i, x i • Complex.orthonormalBasisOneI i)
      = ⇑(MeasurableEquiv.finTwoArrow) := by
    funext x
    simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two, measurableEquivRealProd,
      MeasurableEquiv.finTwoArrow]
  rw [this]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq

open Complex in
lemma p1_rot2 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmem : ((c : ℂ) - s * I) ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_apply]
    simp
    nlinarith [h]
  let a : Circle := ⟨(c : ℂ) - s * I, hmem⟩
  have hR : MeasurePreserving (rotation a) (stdGaussian ℂ) (stdGaussian ℂ) :=
    ⟨(rotation a).continuous.measurable, stdGaussian_map (rotation a)⟩
  have hF : MeasurePreserving measurableEquivRealProd (stdGaussian ℂ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurableEquivRealProd.measurable, p1_stdGaussian_complex⟩
  have hcomp := (hF.comp hR).comp hF.symm
  convert hcomp using 1
  funext p
  have hra : ∀ z, rotation a z = ((c : ℂ) - s * I) * z := fun z => rotation_apply a z
  simp only [Function.comp_apply, hra]
  simp [measurableEquivRealProd, equivRealProdCLM_symm_apply]
  ring

theorem rot_measurePreserving (n : ℕ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (c • p.1 + s • p.2, (-s) • p.1 + c • p.2))
      ((γn n).prod (γn n)) ((γn n).prod (γn n)) := by
  have e := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hpi := measurePreserving_pi (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => p1_rot2 c s h)
  have hcomp := (e.comp hpi).comp e.symm
  convert hcomp using 1
  funext p
  ext i <;> simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- Lebesgue-integrability of `g` against the standard Gaussian density from integrability
under `gaussianReal 0 1`. -/
lemma p1_integrable_pdf {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  simpa [toReal_gaussianPDF] using hg

lemma p1_integrable_poly1 (k : ℕ) : Integrable (fun x : ℝ => (1 + |x|) ^ k) (gaussianReal 0 1) := by
  have h1 : MemLp (id : ℝ → ℝ) k (gaussianReal 0 1) := IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top k)
  have h2 : MemLp (fun x : ℝ => |x|) k (gaussianReal 0 1) := h1.abs
  have h3 : MemLp (fun x : ℝ => 1 + |x|) k (gaussianReal 0 1) := (memLp_const (1:ℝ)).add h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero]; exact integrable_const _
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have h4 := h3.integrable_norm_rpow hk0 (ENNReal.natCast_ne_top k)
  refine h4.congr (Filter.Eventually.of_forall fun x => ?_)
  have hx : (0 : ℝ) ≤ 1 + |x| := by positivity
  show ‖1 + |x|‖ ^ (k : ℝ≥0∞).toReal = (1 + |x|) ^ k
  rw [Real.norm_eq_abs, abs_of_nonneg hx, ENNReal.toReal_natCast, Real.rpow_natCast]

lemma p1_hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : gaussianPDFReal 0 1 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    funext x; simp [gaussianPDFReal]
  rw [h]
  have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
  exact ((h2.exp).const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)

lemma p1_stein1 (ψ : ℝ → ℝ) (C : ℝ) (k : ℕ) (hd : ∀ t, DifferentiableAt ℝ ψ t)
    (hb : ∀ t, |ψ t| ≤ C * (1 + |t|) ^ k) (hbd : ∀ t, |deriv ψ t| ≤ C * (1 + |t|) ^ k) :
    ∫ t, ψ t * t ∂(gaussianReal 0 1) = ∫ t, deriv ψ t ∂(gaussianReal 0 1) := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hdm : Measurable (deriv ψ) := measurable_deriv ψ
  have hpoly : ∀ m, Integrable (fun t => gaussianPDFReal 0 1 t * (C * (1 + |t|) ^ m)) volume :=
    fun m => p1_integrable_pdf ((p1_integrable_poly1 m).const_mul C)
  have hφ0 : ∀ t, 0 ≤ gaussianPDFReal 0 1 t := fun t => gaussianPDFReal_nonneg 0 1 t
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0); simpa using this
  -- integrability facts
  have i1 : Integrable (fun t => ψ t * (-t * gaussianPDFReal 0 1 t)) volume := by
    refine (hpoly (k + 1)).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (hφ0 t)]
    have := hb t
    have h1 : |t| ≤ 1 + |t| := by linarith
    calc |ψ t| * (|t| * gaussianPDFReal 0 1 t)
        ≤ C * (1 + |t|) ^ k * ((1 + |t|) * gaussianPDFReal 0 1 t) := by
          have := hφ0 t
          gcongr
        _ = gaussianPDFReal 0 1 t * (C * (1 + |t|) ^ (k + 1)) := by ring
  have i2 : Integrable (fun t => deriv ψ t * gaussianPDFReal 0 1 t) volume := by
    refine (hpoly k).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_left (hbd t) (hφ0 t)
  have i3 : Integrable (fun t => ψ t * gaussianPDFReal 0 1 t) volume := by
    refine (hpoly k).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 t), mul_comm]
    exact mul_le_mul_of_nonneg_left (hb t) (hφ0 t)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := ψ) (v := gaussianPDFReal 0 1)
    (u' := deriv ψ) (v' := fun t => -t * gaussianPDFReal 0 1 t)
    (fun t _ => (hd t).hasDerivAt) (fun t _ => p1_hasDerivAt_pdf t) i1 i2 i3
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e1 : (fun t => gaussianPDFReal 0 1 t • (ψ t * t)) =
      fun t => -(ψ t * (-t * gaussianPDFReal 0 1 t)) := by
    funext t; simp only [smul_eq_mul]; ring
  have e2 : (fun t => gaussianPDFReal 0 1 t • deriv ψ t) =
      fun t => deriv ψ t * gaussianPDFReal 0 1 t := by
    funext t; simp only [smul_eq_mul]; ring
  rw [e1, e2, integral_neg, hibp, neg_neg]

lemma p1_insertNth_eq {m : ℕ} (j : Fin (m + 1)) (z : Fin m → ℝ) (t : ℝ) :
    (Fin.insertNth j t z : Fin (m + 1) → ℝ) = Fin.insertNth j 0 z + t • Pi.single j 1 := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
  · simp
  · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

lemma p1_insertNth_norm {m : ℕ} (j : Fin (m + 1)) (z : Fin m → ℝ) (t : ℝ) :
    ‖(Fin.insertNth j t z : Fin (m + 1) → ℝ)‖ ≤ |t| + ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
  · simp [norm_nonneg]
  · simp only [Fin.insertNth_apply_succAbove]
    have := norm_le_pi_norm z i'
    have := abs_nonneg t
    linarith

lemma p1_hasDerivAt_insertNth {m : ℕ} (j : Fin (m + 1)) (z : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (Fin.insertNth j t z : Fin (m + 1) → ℝ)) (Pi.single j 1) t := by
  have h : (fun t : ℝ => (Fin.insertNth j t z : Fin (m + 1) → ℝ)) =
      fun t => Fin.insertNth j 0 z + t • (Pi.single j 1 : Fin (m + 1) → ℝ) := by
    funext t; exact p1_insertNth_eq j z t
  rw [h]
  exact ((hasDerivAt_id t).smul_const (Pi.single j 1 : Fin (m + 1) → ℝ)).const_add _
    |>.congr_deriv (by simp)

theorem stein (n : ℕ) (Ψ : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ)
    (hd : ∀ x, DifferentiableAt ℝ Ψ x)
    (hb : ∀ x, |Ψ x| ≤ C * (1 + ‖x‖) ^ k)
    (hbd : ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (1 + ‖x‖) ^ k) (j : Fin n) :
    ∫ x, Ψ x * x j ∂(γn n) = ∫ x, fderiv ℝ Ψ x (Pi.single j 1) ∂(γn n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0); simpa using this
  have hcont : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hMP := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) j).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have he : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.insertNth j p.1 p.2 := fun p => rfl
  -- integrability of both integrands on γn
  have hsingle : ‖(Pi.single j 1 : Fin (m + 1) → ℝ)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  have I1 : Integrable (fun x : Fin (m + 1) → ℝ => Ψ x * x j) (γn (m + 1)) := by
    refine ((integrable_poly (m + 1) (k + 1)).const_mul C).mono' (by fun_prop)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |x j| ≤ 1 + ‖x‖ := by
      have := norm_le_pi_norm x j; rw [Real.norm_eq_abs] at this; linarith
    calc |Ψ x| * |x j| ≤ C * (1 + ‖x‖) ^ k * (1 + ‖x‖) :=
          mul_le_mul (hb x) h1 (abs_nonneg _) (mul_nonneg hC (by positivity))
      _ = C * (1 + ‖x‖) ^ (k + 1) := by ring
  have I2 : Integrable (fun x : Fin (m + 1) → ℝ => fderiv ℝ Ψ x (Pi.single j 1)) (γn (m + 1)) := by
    refine ((integrable_poly (m + 1) k).const_mul C).mono'
      (measurable_fderiv_apply_const ℝ Ψ _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    calc ‖fderiv ℝ Ψ x (Pi.single j 1)‖ ≤ ‖fderiv ℝ Ψ x‖ * ‖(Pi.single j 1 : Fin (m + 1) → ℝ)‖ :=
          (fderiv ℝ Ψ x).le_opNorm _
      _ ≤ C * (1 + ‖x‖) ^ k := by rw [hsingle, mul_one]; exact hbd x
  have hemb := e.symm.measurableEmbedding
  rw [← hMP.integral_comp' (f := e.symm), ← hMP.integral_comp' (f := e.symm)]
  have I1' : Integrable (fun p => Ψ (e.symm p) * e.symm p j)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1)) :=
    (hMP.integrable_comp_emb hemb).2 I1
  have I2' : Integrable (fun p => fderiv ℝ Ψ (e.symm p) (Pi.single j 1))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1)) :=
    (hMP.integrable_comp_emb hemb).2 I2
  rw [integral_prod_symm _ I1', integral_prod_symm _ I2']
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [he]
  -- one-dimensional Stein in the `j`-th coordinate
  have hder : ∀ t, HasDerivAt (fun t => Ψ (Fin.insertNth j t z))
      (fderiv ℝ Ψ (Fin.insertNth j t z) (Pi.single j 1)) t := fun t =>
    (hd _).hasFDerivAt.comp_hasDerivAt t (p1_hasDerivAt_insertNth j z t)
  have hz : ∀ t, (1 + ‖(Fin.insertNth j t z : Fin (m + 1) → ℝ)‖) ^ k ≤
      (1 + ‖z‖) ^ k * (1 + |t|) ^ k := by
    intro t
    rw [← mul_pow]
    gcongr
    have := p1_insertNth_norm j z t
    nlinarith [abs_nonneg t, norm_nonneg z]
  have key := p1_stein1 (fun t => Ψ (Fin.insertNth j t z)) (C * (1 + ‖z‖) ^ k) k
    (fun t => (hder t).differentiableAt)
    (fun t => by
      calc |Ψ (Fin.insertNth j t z)| ≤ C * (1 + ‖(Fin.insertNth j t z : Fin (m + 1) → ℝ)‖) ^ k := hb _
        _ ≤ C * ((1 + ‖z‖) ^ k * (1 + |t|) ^ k) := mul_le_mul_of_nonneg_left (hz t) hC
        _ = _ := by ring)
    (fun t => by
      rw [(hder t).deriv]
      calc |fderiv ℝ Ψ (Fin.insertNth j t z) (Pi.single j 1)|
          ≤ ‖fderiv ℝ Ψ (Fin.insertNth j t z)‖ * ‖(Pi.single j 1 : Fin (m + 1) → ℝ)‖ :=
            (fderiv ℝ Ψ _).le_opNorm _
        _ ≤ C * (1 + ‖(Fin.insertNth j t z : Fin (m + 1) → ℝ)‖) ^ k := by
            rw [hsingle, mul_one]; exact hbd _
        _ ≤ C * ((1 + ‖z‖) ^ k * (1 + |t|) ^ k) := mul_le_mul_of_nonneg_left (hz t) hC
        _ = _ := by ring)
  simp only [Fin.insertNth_apply_same]
  rw [key]
  exact integral_congr_ae (Eventually.of_forall fun t => (hder t).deriv)

theorem ae_diff_of_polyLip {n : ℕ} (f : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ)
    (hf : PolyLip f C k) :
    ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), DifferentiableAt ℝ f x := by
  have hR : ∀ R : ℕ, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      x ∈ Metric.ball (0 : Fin n → ℝ) R → DifferentiableAt ℝ f x := by
    intro R
    have hL : LipschitzOnWith (Real.toNNReal (max C 0 * (1 + 2 * (R:ℝ)) ^ k)) f
        (Metric.ball (0 : Fin n → ℝ) R) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Metric.mem_ball, dist_zero_right] at hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      calc |f x - f y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := hf x y
        _ ≤ max C 0 * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := by
          gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (1 + 2 * (R:ℝ)) ^ k * ‖x - y‖ := by
          have hxy : 1 + ‖x‖ + ‖y‖ ≤ 1 + 2 * (R:ℝ) := by linarith
          have h0 : 0 ≤ max C 0 := le_max_right C 0
          gcongr
    filter_upwards [hL.ae_differentiableWithinAt_of_mem_of_real (μ := volume)] with x hx hxb
    exact (hx hxb).differentiableAt (Metric.isOpen_ball.mem_nhds hxb)
  filter_upwards [ae_all_iff.2 hR] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact hx R (by rw [Metric.mem_ball, dist_zero_right]; exact hR)

lemma p1_pi_ac : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    intro s hs
    rw [Measure.pi_of_empty μ]; rw [Measure.pi_of_empty ν] at hs; exact hs
  | n + 1, μ, ν, _, _, h => by
    have e1 := measurePreserving_piFinSuccAbove μ 0
    have e2 := measurePreserving_piFinSuccAbove ν 0
    have hac : (μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j)) ≪
        (ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j)) :=
      (h 0).prod (p1_pi_ac n _ _ (fun j => h _))
    rw [← e1.map_eq, ← e2.map_eq] at hac
    have := hac.map (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable
    rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at this

lemma p1_γn_ac (n : ℕ) : γn n ≪ (volume : Measure (Fin n → ℝ)) := by
  unfold γn
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl]
  exact p1_pi_ac n _ _ (fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero)

theorem ae_affine_of_ae_volume {n : ℕ} {P : (Fin n → ℝ) → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)), P z) (x : Fin n → ℝ) (c s : ℝ) (hs : s ≠ 0) :
    ∀ᵐ y ∂(γn n), P (c • x + s • y) := by
  apply p1_γn_ac n
  have h1 : Measure.QuasiMeasurePreserving (fun y : Fin n → ℝ => c • x + y) volume volume :=
    (measurePreserving_add_left volume (c • x)).quasiMeasurePreserving
  have h2 : Measure.QuasiMeasurePreserving (fun y : Fin n → ℝ => s • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hs
  exact (h1.comp h2).ae hP

/-! ## P2a: entropy ≤ Fisher information (rotation proof) -/

structure P2aHyp {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε C : ℝ) (k : ℕ) : Prop where
  pos : 0 < ε
  ge : ∀ x, ε ≤ f x
  lip : PolyLip f C k

section P2a
variable {n : ℕ}

lemma p2a_one_add_le_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (1 + a + b) ^ m ≤ (1 + a) ^ m * (1 + b) ^ m := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) m

lemma p2a_pow_mono (a : ℝ) (ha : 0 ≤ a) {p q : ℕ} (h : p ≤ q) : (1 + a) ^ p ≤ (1 + a) ^ q :=
  pow_le_pow_right₀ (by linarith) h

lemma p2a_one_le_pow (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : 1 ≤ (1 + a) ^ m :=
  one_le_pow₀ (by linarith)

lemma p2a_norm_comb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Fin n → ℝ) :
    ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := by gcongr
    _ = _ := by ring

lemma p2a_int1 (h : (Fin n → ℝ) → ℝ) (hm : AEStronglyMeasurable h (γn n)) (K : ℝ) (m : ℕ)
    (hb : ∀ x, |h x| ≤ K * (1 + ‖x‖) ^ m) : Integrable h (γn n) :=
  ((integrable_poly n m).const_mul K).mono' hm
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

lemma p2a_intP (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hm : AEStronglyMeasurable h ((γn n).prod (γn n))) (K : ℝ) (m : ℕ)
    (hb : ∀ p, |h p| ≤ K * ((1 + ‖p.1‖) ^ m * (1 + ‖p.2‖) ^ m)) :
    Integrable h ((γn n).prod (γn n)) := by
  have := ((integrable_poly n m).mul_prod (integrable_poly n m)).const_mul K
  exact this.mono' hm (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hb p)

lemma p2a_clm_apply (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma p2a_norm_single_le (i : Fin n) : ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma p2a_abs_log_le {ε u : ℝ} (hε : 0 < ε) (hu : ε ≤ u) : |Real.log u| ≤ u + |Real.log ε| := by
  rcases le_or_gt 1 u with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    have := abs_nonneg (Real.log ε); linarith
  · have hl : Real.log u < 0 := Real.log_neg (by linarith) h1
    have hle : Real.log ε ≤ Real.log u := Real.log_le_log hε hu
    rw [abs_of_neg hl, abs_of_neg (by linarith)]; linarith

variable {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

lemma P2aHyp.lip' (H : P2aHyp f ε C k) (x y : Fin n → ℝ) :
    |f x - f y| ≤ |C| * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := by
  refine (H.lip x y).trans ?_
  gcongr
  exact le_abs_self C

lemma P2aHyp.lipOn (H : P2aHyp f ε C k) (x : Fin n → ℝ) :
    LipschitzOnWith (|C| * (3 + 2 * ‖x‖) ^ k).toNNReal f (Metric.ball x 1) := by
  apply LipschitzOnWith.of_dist_le'
  intro a ha b hb
  rw [Real.dist_eq, dist_eq_norm]
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  have ha' : ‖a‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' a x; linarith
  have hb' : ‖b‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' b x; linarith
  refine (H.lip' a b).trans ?_
  have hab : 1 + ‖a‖ + ‖b‖ ≤ 3 + 2 * ‖x‖ := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hab k) (abs_nonneg _)) (norm_nonneg _)

lemma P2aHyp.cont (H : P2aHyp f ε C k) : Continuous f :=
  continuous_iff_continuousAt.2 fun x =>
    (H.lipOn x).continuousOn.continuousAt (Metric.ball_mem_nhds x one_pos)

lemma P2aHyp.fpos (H : P2aHyp f ε C k) (x : Fin n → ℝ) : 0 < f x := lt_of_lt_of_le H.pos (H.ge x)

lemma P2aHyp.fderiv_le (H : P2aHyp f ε C k) (x : Fin n → ℝ) :
    ‖fderiv ℝ f x‖ ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k := by
  have h3 : |C| * (3 + 2 * ‖x‖) ^ k ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k := by
    rw [mul_assoc, ← mul_pow]; gcongr; linarith [norm_nonneg x]
  by_cases hd : DifferentiableAt ℝ f x
  · have := hd.hasFDerivAt.le_of_lipschitzOn (Metric.ball_mem_nhds x one_pos) (H.lipOn x)
    rw [Real.coe_toNNReal _ (by positivity)] at this
    exact this.trans h3
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; positivity

lemma P2aHyp.fderiv_apply_le (H : P2aHyp f ε C k) (x v : Fin n → ℝ) :
    |fderiv ℝ f x v| ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k * ‖v‖ := by
  have := (fderiv ℝ f x).le_opNorm v
  rw [Real.norm_eq_abs] at this
  exact this.trans (by gcongr; exact H.fderiv_le x)

lemma P2aHyp.pd_le (H : P2aHyp f ε C k) (x : Fin n → ℝ) (i : Fin n) :
    |pd f x i| ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k := by
  have := H.fderiv_apply_le x (Pi.single i 1)
  unfold pd
  refine this.trans ?_
  have := p2a_norm_single_le (n := n) i
  calc |C| * 3 ^ k * (1 + ‖x‖) ^ k * ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖
      ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k * 1 := by gcongr
    _ = _ := mul_one _

lemma P2aHyp.f_le (H : P2aHyp f ε C k) (x : Fin n → ℝ) :
    f x ≤ (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) := by
  have h1 := H.lip' x 0
  simp only [norm_zero, add_zero, sub_zero] at h1
  have h2 : f x ≤ |f 0| + |C| * (1 + ‖x‖) ^ k * ‖x‖ := by
    have := le_abs_self (f x - f 0); have := le_abs_self (f 0); linarith
  have h3 : (1:ℝ) ≤ (1 + ‖x‖) ^ (k + 1) := p2a_one_le_pow _ (norm_nonneg x) _
  have h4 : (1 + ‖x‖) ^ k * ‖x‖ ≤ (1 + ‖x‖) ^ (k + 1) := by
    rw [pow_succ]; gcongr; linarith
  have h5 : |C| * ((1 + ‖x‖) ^ k * ‖x‖) ≤ |C| * (1 + ‖x‖) ^ (k + 1) := by gcongr
  nlinarith [abs_nonneg (f 0)]

lemma P2aHyp.measurable_pd (_H : P2aHyp f ε C k) (i : Fin n) :
    Measurable (fun x => pd f x i) := by
  unfold pd; exact measurable_fderiv_apply_const ℝ f _

lemma P2aHyp.measurable_fderiv_apply (_H : P2aHyp f ε C k) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ f p.1 p.2) := by
  have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ f p.1 p.2) =
      fun p => ∑ i, pd f p.1 i * p.2 i := by
    funext p; rw [p2a_clm_apply]; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_fderiv_apply_const ℝ f _).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

lemma P2aHyp.ae_diff (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0) (x : Fin n → ℝ) :
    ∀ᵐ y ∂(γn n), DifferentiableAt ℝ f (Real.cos θ • x + Real.sin θ • y) :=
  ae_affine_of_ae_volume (ae_diff_of_polyLip f C k H.lip) x _ _ hs

end P2a

section P2a2
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

/-- `u_θ(x) = ∫ f(cos θ x + sin θ y) dγ(y)`. -/
noncomputable def p2a_u (f : (Fin n → ℝ) → ℝ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, f (Real.cos θ • x + Real.sin θ • y) ∂(γn n)

/-- `∂_θ u_θ(x)`. -/
noncomputable def p2a_ud (f : (Fin n → ℝ) → ℝ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) (-(Real.sin θ) • x + Real.cos θ • y) ∂(γn n)

/-- `w_j(x) = ∫ ∂_j f(cos θ x + sin θ y) dγ(y)`. -/
noncomputable def p2a_w (f : (Fin n → ℝ) → ℝ) (θ : ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ y, pd f (Real.cos θ • x + Real.sin θ • y) j ∂(γn n)

/-- the moment constant `∫ (1+‖y‖)^m`. -/
noncomputable def p2a_M (n m : ℕ) : ℝ := ∫ y, (1 + ‖y‖) ^ m ∂(γn n)

lemma p2a_M_nonneg (n m : ℕ) : 0 ≤ p2a_M n m :=
  integral_nonneg fun y => by positivity

lemma p2a_comb_pow (θ : ℝ) (x y : Fin n → ℝ) (m : ℕ) :
    (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  have h := p2a_norm_comb _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) x y
  calc (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ m ≤ (1 + ‖x‖ + ‖y‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
    _ ≤ _ := p2a_one_add_le_mul _ _ (norm_nonneg _) (norm_nonneg _) m

lemma p2a_comb_pow' (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : Fin n → ℝ) (m : ℕ) :
    (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  have h := p2a_norm_comb _ _ ha hb x y
  calc (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖ + ‖y‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
    _ ≤ _ := p2a_one_add_le_mul _ _ (norm_nonneg _) (norm_nonneg _) m

lemma p2a_sum_le_mul (x y : Fin n → ℝ) : ‖x‖ + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

lemma p2a_curve_cont (θ : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Real.cos θ • p.1 + Real.sin θ • p.2) := by
  fun_prop

lemma P2aHyp.f_comb_le (H : P2aHyp f ε C k) (θ : ℝ) (x y : Fin n → ℝ) :
    |f (Real.cos θ • x + Real.sin θ • y)| ≤
      (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1) := by
  rw [abs_of_pos (H.fpos _)]
  refine (H.f_le _).trans ?_
  calc (|f 0| + |C|) * (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ (k + 1)
      ≤ (|f 0| + |C|) * ((1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (p2a_comb_pow θ x y (k + 1)) (by positivity)
    _ = _ := by ring

lemma P2aHyp.integrable_comb (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    Integrable (fun y => f (Real.cos θ • x + Real.sin θ • y)) (γn n) := by
  refine p2a_int1 _ ?_ ((|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1)) (k + 1) fun y => ?_
  · exact (H.cont.comp (by fun_prop)).aestronglyMeasurable
  · exact H.f_comb_le θ x y

lemma P2aHyp.u_ge (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) : ε ≤ p2a_u f θ x := by
  unfold p2a_u
  have := integral_mono (integrable_const ε) (H.integrable_comb θ x) (fun y => H.ge _)
  simpa using this

lemma P2aHyp.u_pos (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) : 0 < p2a_u f θ x :=
  lt_of_lt_of_le H.pos (H.u_ge θ x)

lemma P2aHyp.u_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    p2a_u f θ x ≤ (|f 0| + |C|) * p2a_M n (k + 1) * (1 + ‖x‖) ^ (k + 1) := by
  unfold p2a_u p2a_M
  have hint : Integrable (fun y => (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1))
      (γn n) := (integrable_poly n (k + 1)).const_mul _
  calc ∫ y, f (Real.cos θ • x + Real.sin θ • y) ∂(γn n)
      ≤ ∫ y, (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1) ∂(γn n) :=
        integral_mono (H.integrable_comb θ x) hint
          (fun y => (le_abs_self _).trans (H.f_comb_le θ x y))
    _ = _ := by rw [integral_const_mul]; ring

lemma P2aHyp.u_stronglyMeasurable (H : P2aHyp f ε C k) (θ : ℝ) :
    StronglyMeasurable (p2a_u f θ) := by
  unfold p2a_u
  refine StronglyMeasurable.integral_prod_right
    (f := fun x y => f (Real.cos θ • x + Real.sin θ • y)) ?_
  exact (H.cont.comp (p2a_curve_cont θ)).stronglyMeasurable

lemma P2aHyp.u_cont_theta (H : P2aHyp f ε C k) (x : Fin n → ℝ) :
    Continuous (fun θ => p2a_u f θ x) := by
  unfold p2a_u
  refine continuous_of_dominated (bound := fun y =>
    (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1)) ?_ ?_ ?_ ?_
  · intro θ; exact (H.cont.comp (by fun_prop)).aestronglyMeasurable
  · intro θ; exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact H.f_comb_le θ x y
  · exact (integrable_poly n (k + 1)).const_mul _
  · exact Eventually.of_forall fun y => H.cont.comp (by fun_prop)

lemma P2aHyp.fderiv_comb_le (H : P2aHyp f ε C k) (θ : ℝ) (x y : Fin n → ℝ) :
    |fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) (-(Real.sin θ) • x + Real.cos θ • y)| ≤
      |C| * 3 ^ k * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1) := by
  refine (H.fderiv_apply_le _ _).trans ?_
  have h1 := p2a_comb_pow θ x y k
  have h2 : ‖-(Real.sin θ) • x + Real.cos θ • y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) :=
    (p2a_norm_comb _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one θ)
      (Real.abs_cos_le_one θ) x y).trans (p2a_sum_le_mul x y)
  calc |C| * 3 ^ k * (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ k *
        ‖-(Real.sin θ) • x + Real.cos θ • y‖
      ≤ |C| * 3 ^ k * ((1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) * ((1 + ‖x‖) * (1 + ‖y‖)) := by
        gcongr
    _ = _ := by ring

lemma P2aHyp.ud_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    |p2a_ud f θ x| ≤ |C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖x‖) ^ (k + 1) := by
  unfold p2a_ud p2a_M
  have hint : Integrable (fun y => |C| * 3 ^ k * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1))
      (γn n) := (integrable_poly n (k + 1)).const_mul _
  have := norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact H.fderiv_comb_le θ x y)
  rw [Real.norm_eq_abs, integral_const_mul] at this
  linarith

lemma p2a_curve_hasDerivAt (x y : Fin n → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => Real.cos θ • x + Real.sin θ • y)
      (-(Real.sin θ) • x + Real.cos θ • y) θ :=
  ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)

lemma p2a_curve_lip (x y : Fin n → ℝ) (a b : ℝ) :
    ‖(Real.cos a • x + Real.sin a • y) - (Real.cos b • x + Real.sin b • y)‖ ≤
      |a - b| * (‖x‖ + ‖y‖) := by
  have : (Real.cos a • x + Real.sin a • y) - (Real.cos b • x + Real.sin b • y) =
      (Real.cos a - Real.cos b) • x + (Real.sin a - Real.sin b) • y := by
    simp only [sub_smul]; abel
  rw [this]
  calc _ ≤ ‖(Real.cos a - Real.cos b) • x‖ + ‖(Real.sin a - Real.sin b) • y‖ := norm_add_le _ _
    _ = |Real.cos a - Real.cos b| * ‖x‖ + |Real.sin a - Real.sin b| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |a - b| * ‖x‖ + |a - b| * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le a b) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le a b) (norm_nonneg _))
    _ = _ := by ring

lemma p2a_nnabs_eq (b : ℝ) (hb : 0 ≤ b) : Real.nnabs b = b.toNNReal := by
  ext; simp [abs_of_nonneg hb, Real.coe_toNNReal _ hb]

lemma P2aHyp.hasDerivAt_u (H : P2aHyp f ε C k) (x : Fin n → ℝ) (θ₀ : ℝ)
    (hs : Real.sin θ₀ ≠ 0) :
    HasDerivAt (fun θ => p2a_u f θ x) (p2a_ud f θ₀ x) θ₀ := by
  unfold p2a_u p2a_ud
  set bound : (Fin n → ℝ) → ℝ := fun y => |C| * (1 + ‖x‖ + ‖y‖ + (‖x‖ + ‖y‖)) ^ k * (‖x‖ + ‖y‖)
  have hbnn : ∀ y, 0 ≤ bound y := fun y => by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := bound)
    (F := fun θ y => f (Real.cos θ • x + Real.sin θ • y)) Filter.univ_mem
    (Eventually.of_forall fun θ => (H.cont.comp (by fun_prop)).aestronglyMeasurable)
    (H.integrable_comb θ₀ x) ?_ ?_ ?_ ?_).2
  · exact (H.measurable_fderiv_apply.comp (by fun_prop :
      Measurable fun y : Fin n → ℝ => (Real.cos θ₀ • x + Real.sin θ₀ • y,
        -(Real.sin θ₀) • x + Real.cos θ₀ • y))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [p2a_nnabs_eq _ (hbnn y)]
    refine LipschitzOnWith.of_dist_le' fun a _ b _ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    refine (H.lip' _ _).trans ?_
    have ha := p2a_norm_comb _ _ (Real.abs_cos_le_one a) (Real.abs_sin_le_one a) x y
    have hb := p2a_norm_comb _ _ (Real.abs_cos_le_one b) (Real.abs_sin_le_one b) x y
    have hl := p2a_curve_lip x y a b
    calc |C| * (1 + ‖Real.cos a • x + Real.sin a • y‖ + ‖Real.cos b • x + Real.sin b • y‖) ^ k *
          ‖Real.cos a • x + Real.sin a • y - (Real.cos b • x + Real.sin b • y)‖
        ≤ |C| * (1 + ‖x‖ + ‖y‖ + (‖x‖ + ‖y‖)) ^ k * (|a - b| * (‖x‖ + ‖y‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
            (abs_nonneg _)) hl (norm_nonneg _) (by positivity)
    _ = _ := by simp only [bound]; ring
  · refine p2a_int1 _ ?_ (|C| * 2 ^ k * (1 + ‖x‖) ^ (k + 1)) (k + 1) fun y => ?_
    · exact (by fun_prop : Continuous bound).aestronglyMeasurable
    · rw [abs_of_nonneg (hbnn y)]
      have hP := p2a_sum_le_mul x y
      have h1 : 1 + ‖x‖ + ‖y‖ + (‖x‖ + ‖y‖) ≤ 2 * ((1 + ‖x‖) * (1 + ‖y‖)) := by
        nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
      calc bound y ≤ |C| * (2 * ((1 + ‖x‖) * (1 + ‖y‖))) ^ k * ((1 + ‖x‖) * (1 + ‖y‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k)
              (abs_nonneg _)) hP (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, mul_pow, pow_succ, pow_succ]; ring
  · filter_upwards [H.ae_diff θ₀ hs x] with y hy
    exact hy.hasFDerivAt.comp_hasDerivAt θ₀ (p2a_curve_hasDerivAt x y θ₀)

end P2a2

section P2a3
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

/-- the candidate derivative of `u_θ` at `x`. -/
noncomputable def p2a_uD (f : (Fin n → ℝ) → ℝ) (θ : ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∫ y, Real.cos θ • fderiv ℝ f (Real.cos θ • x + Real.sin θ • y) ∂(γn n)

lemma P2aHyp.hasFDerivAt_u_aux (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0)
    (x : Fin n → ℝ) :
    Integrable (fun y => Real.cos θ • fderiv ℝ f (Real.cos θ • x + Real.sin θ • y)) (γn n) ∧
      HasFDerivAt (p2a_u f θ) (p2a_uD f θ x) x := by
  unfold p2a_u p2a_uD
  set bound : (Fin n → ℝ) → ℝ := fun y => |C| * (3 + 2 * ‖x‖ + 2 * ‖y‖) ^ k
  have hbnn : ∀ y, 0 ≤ bound y := fun y => by positivity
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (bound := bound)
    (F := fun x' y => f (Real.cos θ • x' + Real.sin θ • y)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => (H.cont.comp (by fun_prop)).aestronglyMeasurable)
    (H.integrable_comb θ x) ?_ ?_ ?_ ?_
  · exact (((measurable_fderiv ℝ f).comp (by fun_prop :
      Measurable fun y : Fin n → ℝ => Real.cos θ • x + Real.sin θ • y)).const_smul
        (Real.cos θ)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [p2a_nnabs_eq _ (hbnn y)]
    refine LipschitzOnWith.of_dist_le' fun a ha b hb => ?_
    rw [Real.dist_eq, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at ha hb
    have ha' : ‖a‖ ≤ ‖x‖ + 1 := by have := norm_le_norm_add_norm_sub' a x; linarith
    have hb' : ‖b‖ ≤ ‖x‖ + 1 := by have := norm_le_norm_add_norm_sub' b x; linarith
    refine (H.lip' _ _).trans ?_
    have h1 := p2a_norm_comb _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) a y
    have h2 := p2a_norm_comb _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) b y
    have h3 : ‖Real.cos θ • a + Real.sin θ • y - (Real.cos θ • b + Real.sin θ • y)‖ ≤ ‖a - b‖ := by
      rw [show Real.cos θ • a + Real.sin θ • y - (Real.cos θ • b + Real.sin θ • y) =
        Real.cos θ • (a - b) by rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs]
      calc |Real.cos θ| * ‖a - b‖ ≤ 1 * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _)
        _ = _ := one_mul _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith) k) (abs_nonneg _)) h3 (norm_nonneg _) (by positivity)
  · refine p2a_int1 _ ?_ (|C| * 3 ^ k * (1 + ‖x‖) ^ k) k fun y => ?_
    · exact (by fun_prop : Continuous bound).aestronglyMeasurable
    · rw [abs_of_nonneg (hbnn y)]
      have h1 : 3 + 2 * ‖x‖ + 2 * ‖y‖ ≤ 3 * ((1 + ‖x‖) * (1 + ‖y‖)) := by
        nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
      calc bound y ≤ |C| * (3 * ((1 + ‖x‖) * (1 + ‖y‖))) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) (abs_nonneg _)
        _ = _ := by rw [mul_pow, mul_pow]; ring
  · filter_upwards [H.ae_diff θ hs x] with y hy
    have haff : HasFDerivAt (fun x' : Fin n → ℝ => Real.cos θ • x' + Real.sin θ • y)
        (Real.cos θ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
      ((hasFDerivAt_id x).const_smul (Real.cos θ)).add_const _
    refine (hy.hasFDerivAt.comp x haff).congr_fderiv ?_
    ext v; simp

lemma P2aHyp.hasFDerivAt_u (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0)
    (x : Fin n → ℝ) : HasFDerivAt (p2a_u f θ) (p2a_uD f θ x) x :=
  (H.hasFDerivAt_u_aux θ hs x).2

lemma P2aHyp.u_cont (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    Continuous (p2a_u f θ) :=
  continuous_iff_continuousAt.2 fun x => (H.hasFDerivAt_u θ hs x).continuousAt

lemma P2aHyp.pd_u (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0) (x : Fin n → ℝ)
    (j : Fin n) : pd (p2a_u f θ) x j = Real.cos θ * p2a_w f θ x j := by
  unfold pd
  rw [(H.hasFDerivAt_u θ hs x).fderiv]
  unfold p2a_uD p2a_w
  rw [ContinuousLinearMap.integral_apply (H.hasFDerivAt_u_aux θ hs x).1, ← integral_const_mul]
  rfl

lemma P2aHyp.uD_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    ‖p2a_uD f θ x‖ ≤ |C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖x‖) ^ (k + 1) := by
  unfold p2a_uD p2a_M
  have hint : Integrable (fun y => |C| * 3 ^ k * (1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1))
      (γn n) := (integrable_poly n (k + 1)).const_mul _
  have := norm_integral_le_of_norm_le
    (f := fun y => Real.cos θ • fderiv ℝ f (Real.cos θ • x + Real.sin θ • y)) hint
    (Eventually.of_forall fun y => by
    show ‖Real.cos θ • fderiv ℝ f (Real.cos θ • x + Real.sin θ • y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := H.fderiv_le (Real.cos θ • x + Real.sin θ • y)
    have h2 := p2a_comb_pow θ x y (k + 1)
    have h3 : (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ k ≤
        (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ (k + 1) :=
      p2a_pow_mono _ (norm_nonneg _) (Nat.le_succ k)
    calc |Real.cos θ| * ‖fderiv ℝ f (Real.cos θ • x + Real.sin θ • y)‖
        ≤ 1 * (|C| * 3 ^ k * (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ k) :=
          mul_le_mul (Real.abs_cos_le_one θ) h1 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (|C| * 3 ^ k * ((1 + ‖x‖) ^ (k + 1) * (1 + ‖y‖) ^ (k + 1))) := by
          gcongr; exact h3.trans h2
      _ = _ := by ring)
  rw [integral_const_mul] at this
  linarith

lemma P2aHyp.fderiv_u_le (H : P2aHyp f ε C k) (θ : ℝ) (hs : Real.sin θ ≠ 0)
    (x : Fin n → ℝ) :
    ‖fderiv ℝ (p2a_u f θ) x‖ ≤ |C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖x‖) ^ (k + 1) := by
  rw [(H.hasFDerivAt_u θ hs x).fderiv]; exact H.uD_le θ x

lemma P2aHyp.ud_stronglyMeasurable (H : P2aHyp f ε C k) (θ : ℝ) :
    StronglyMeasurable (p2a_ud f θ) := by
  unfold p2a_ud
  refine StronglyMeasurable.integral_prod_right
    (f := fun x y => fderiv ℝ f (Real.cos θ • x + Real.sin θ • y)
      (-(Real.sin θ) • x + Real.cos θ • y)) ?_
  exact (H.measurable_fderiv_apply.comp (by fun_prop :
      Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => (Real.cos θ • p.1 + Real.sin θ • p.2,
        -(Real.sin θ) • p.1 + Real.cos θ • p.2))).stronglyMeasurable

lemma P2aHyp.w_stronglyMeasurable (H : P2aHyp f ε C k) (θ : ℝ) (j : Fin n) :
    StronglyMeasurable (fun x => p2a_w f θ x j) := by
  unfold p2a_w
  refine StronglyMeasurable.integral_prod_right
    (f := fun x y => pd f (Real.cos θ • x + Real.sin θ • y) j) ?_
  exact ((H.measurable_pd j).comp (by fun_prop :
      Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        Real.cos θ • p.1 + Real.sin θ • p.2)).stronglyMeasurable

end P2a3

section P2a4
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

noncomputable def p2a_Λ (f : (Fin n → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, p2a_u f θ x * Real.log (p2a_u f θ x) ∂(γn n)

noncomputable def p2a_Λd (f : (Fin n → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, (Real.log (p2a_u f θ x) + 1) * p2a_ud f θ x ∂(γn n)

/-- constant bounding `u`. -/
noncomputable def p2a_Bu (f : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ) : ℝ :=
  (|f 0| + |C|) * p2a_M n (k + 1)

lemma p2a_Bu_nonneg (f : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ) : 0 ≤ p2a_Bu f C k :=
  mul_nonneg (by positivity) (p2a_M_nonneg _ _)

lemma P2aHyp.u_le' (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    p2a_u f θ x ≤ p2a_Bu f C k * (1 + ‖x‖) ^ (k + 1) := H.u_le θ x

lemma P2aHyp.abs_log_u_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    |Real.log (p2a_u f θ x)| + 1 ≤
      (p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖x‖) ^ (k + 1) := by
  have h1 := p2a_abs_log_le H.pos (H.u_ge θ x)
  have h2 := H.u_le' θ x
  have h3 := p2a_one_le_pow _ (norm_nonneg x) (k + 1)
  have h4 : 0 ≤ |Real.log ε| + 1 := by positivity
  nlinarith

lemma P2aHyp.phi_u_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    |p2a_u f θ x * Real.log (p2a_u f θ x)| ≤
      p2a_Bu f C k * (p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖x‖) ^ (2 * (k + 1)) := by
  rw [abs_mul, abs_of_pos (H.u_pos θ x), two_mul, pow_add]
  have h1 := H.abs_log_u_le θ x
  have h2 := H.u_le' θ x
  have h0 := (H.u_pos θ x).le
  calc p2a_u f θ x * |Real.log (p2a_u f θ x)|
      ≤ (p2a_Bu f C k * (1 + ‖x‖) ^ (k + 1)) *
          ((p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖x‖) ^ (k + 1)) :=
        mul_le_mul h2 (by linarith) (abs_nonneg _) (by positivity [p2a_Bu_nonneg f C k])
    _ = _ := by ring

lemma P2aHyp.dphi_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) :
    |(Real.log (p2a_u f θ x) + 1) * p2a_ud f θ x| ≤
      (p2a_Bu f C k + |Real.log ε| + 1) * (|C| * 3 ^ k * p2a_M n (k + 1)) *
        (1 + ‖x‖) ^ (2 * (k + 1)) := by
  rw [abs_mul, two_mul, pow_add]
  have h1 := H.abs_log_u_le θ x
  have h1' : |Real.log (p2a_u f θ x) + 1| ≤ |Real.log (p2a_u f θ x)| + 1 :=
    (abs_add_le _ _).trans (by simp)
  have h2 := H.ud_le θ x
  calc |Real.log (p2a_u f θ x) + 1| * |p2a_ud f θ x|
      ≤ ((p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖x‖) ^ (k + 1)) *
          (|C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖x‖) ^ (k + 1)) :=
        mul_le_mul (h1'.trans h1) h2 (abs_nonneg _)
          (by have := p2a_Bu_nonneg f C k; positivity)
    _ = _ := by ring

lemma P2aHyp.phi_u_meas (H : P2aHyp f ε C k) (θ : ℝ) :
    AEStronglyMeasurable (fun x => p2a_u f θ x * Real.log (p2a_u f θ x)) (γn n) :=
  (Real.continuous_mul_log.measurable.comp
    (H.u_stronglyMeasurable θ).measurable).aestronglyMeasurable

lemma P2aHyp.Λ_cont (H : P2aHyp f ε C k) : Continuous (p2a_Λ f) := by
  unfold p2a_Λ
  refine continuous_of_dominated (bound := fun x =>
    p2a_Bu f C k * (p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖x‖) ^ (2 * (k + 1)))
    (fun θ => H.phi_u_meas θ) (fun θ => Eventually.of_forall fun x => ?_)
    ((integrable_poly n _).const_mul _) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]; exact H.phi_u_le θ x
  · exact Real.continuous_mul_log.comp (H.u_cont_theta x)

lemma P2aHyp.hasDerivAt_Λ (H : P2aHyp f ε C k) (θ₀ : ℝ) (h0 : 0 < θ₀) (h1 : θ₀ < Real.pi) :
    HasDerivAt (p2a_Λ f) (p2a_Λd f θ₀) θ₀ := by
  unfold p2a_Λ p2a_Λd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun θ x => p2a_u f θ x * Real.log (p2a_u f θ x))
    (F' := fun θ x => (Real.log (p2a_u f θ x) + 1) * p2a_ud f θ x)
    (bound := fun x => (p2a_Bu f C k + |Real.log ε| + 1) * (|C| * 3 ^ k * p2a_M n (k + 1)) *
        (1 + ‖x‖) ^ (2 * (k + 1)))
    (Ioo_mem_nhds h0 h1) (Eventually.of_forall fun θ => H.phi_u_meas θ) ?_ ?_ ?_ ?_ ?_).2
  · exact p2a_int1 _ (H.phi_u_meas θ₀) _ _ (H.phi_u_le θ₀)
  · exact (((Real.measurable_log.comp (H.u_stronglyMeasurable θ₀).measurable).add_const 1).mul
      (H.ud_stronglyMeasurable θ₀).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun x θ _ => by rw [Real.norm_eq_abs]; exact H.dphi_le θ x
  · exact (integrable_poly n _).const_mul _
  · refine Eventually.of_forall fun x θ hθ => ?_
    have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    exact (Real.hasDerivAt_mul_log (H.u_pos θ x).ne').comp θ (H.hasDerivAt_u x θ hs)

lemma P2aHyp.u_zero (H : P2aHyp f ε C k) (x : Fin n → ℝ) : p2a_u f 0 x = f x := by
  unfold p2a_u; simp

lemma P2aHyp.u_pi_div_two (_H : P2aHyp f ε C k) (x : Fin n → ℝ) :
    p2a_u f (Real.pi / 2) x = ∫ y, f y ∂(γn n) := by
  unfold p2a_u; simp

lemma P2aHyp.Λ_zero (H : P2aHyp f ε C k) :
    p2a_Λ f 0 = ∫ x, f x * Real.log (f x) ∂(γn n) := by
  unfold p2a_Λ; simp_rw [H.u_zero]

lemma P2aHyp.Λ_pi_div_two (H : P2aHyp f ε C k) :
    p2a_Λ f (Real.pi / 2) = (∫ y, f y ∂(γn n)) * Real.log (∫ y, f y ∂(γn n)) := by
  unfold p2a_Λ; simp_rw [H.u_pi_div_two]; simp

end P2a4

section P2a5
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

lemma p2a_rot_integral (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hm : AEStronglyMeasurable h ((γn n).prod (γn n))) :
    ∫ p, h (c • p.1 + s • p.2, (-s) • p.1 + c • p.2) ∂((γn n).prod (γn n)) =
      ∫ q, h q ∂((γn n).prod (γn n)) := by
  have hR := rot_measurePreserving n c s hcs
  rw [← integral_map hR.measurable.aemeasurable (by rw [hR.map_eq]; exact hm), hR.map_eq]

lemma p2a_rot_inv (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a b : Fin n → ℝ) :
    c • (c • a + s • b) + (-s) • ((-s) • a + c • b) = a := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (a i) * hcs

lemma p2a_abs_sum_le {ι : Type*} (t : Finset ι) (a : ι → ℝ) (K : ℝ)
    (h : ∀ j ∈ t, |a j| ≤ K) : |∑ j ∈ t, a j| ≤ t.card * K :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum h)

lemma p2a_pointwise_amgm (a g l : ℝ) (hg : 0 < g) (hl : 0 < l) :
    |a| ≤ a ^ 2 / g / (2 * l) + l * g / 2 := by
  rw [div_div, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|a| - l * g), sq_abs a, abs_nonneg a, mul_pos hg hl]

lemma p2a_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (a g : α → ℝ) (ε : ℝ) (hε : 0 < ε) (hg : ∀ y, ε ≤ g y)
    (ha : Integrable a μ) (hgi : Integrable g μ) (hag : Integrable (fun y => a y ^ 2 / g y) μ) :
    (∫ y, a y ∂μ) ^ 2 ≤ (∫ y, g y ∂μ) * ∫ y, a y ^ 2 / g y ∂μ := by
  set G := ∫ y, g y ∂μ
  set P := ∫ y, a y ^ 2 / g y ∂μ
  have hG : ε ≤ G := by
    have := integral_mono (integrable_const ε) hgi hg; simpa using this
  have hGpos : 0 < G := lt_of_lt_of_le hε hG
  have hgpos : ∀ y, 0 < g y := fun y => lt_of_lt_of_le hε (hg y)
  have hP : 0 ≤ P := integral_nonneg fun y => div_nonneg (sq_nonneg _) (hgpos y).le
  have key : ∀ l > 0, |∫ y, a y ∂μ| ≤ P / (2 * l) + l * G / 2 := by
    intro l hl
    refine (abs_integral_le_integral_abs).trans ?_
    have h1 : Integrable (fun y => a y ^ 2 / g y / (2 * l) + l * g y / 2) μ :=
      (hag.div_const _).add ((hgi.const_mul l).div_const _)
    refine (integral_mono ha.abs h1 fun y => p2a_pointwise_amgm (a y) (g y) l (hgpos y) hl).trans
      (le_of_eq ?_)
    rw [integral_add (hag.div_const _) ((hgi.const_mul l).div_const _), integral_div,
      integral_div, integral_const_mul]
  rw [← sq_abs]
  set W := |∫ y, a y ∂μ|
  rcases (abs_nonneg (∫ y, a y ∂μ)).eq_or_lt with hW | hW
  · have hW0 : W = 0 := hW.symm
    rw [hW0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hGpos.le hP
  · have := key (W / G) (div_pos hW hGpos)
    have e1 : P / (2 * (W / G)) = P * G / (2 * W) := by field_simp
    have e2 : W / G * G / 2 = W / 2 := by field_simp
    rw [e1, e2] at this
    have e3 : P * G / (2 * W) * (2 * W) = P * G := div_mul_cancel₀ _ (by positivity)
    nlinarith

lemma P2aHyp.pd_comb_le (H : P2aHyp f ε C k) (θ : ℝ) (x y : Fin n → ℝ) (j : Fin n) :
    |pd f (Real.cos θ • x + Real.sin θ • y) j| ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k := by
  refine (H.pd_le _ j).trans ?_
  calc |C| * 3 ^ k * (1 + ‖Real.cos θ • x + Real.sin θ • y‖) ^ k
      ≤ |C| * 3 ^ k * ((1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) :=
        mul_le_mul_of_nonneg_left (p2a_comb_pow θ x y k) (by positivity)
    _ = _ := by ring

/-- `K_f(z) = (∑ (∂_i f)²)/f`. -/
noncomputable def p2a_Kf (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i, pd f z i ^ 2) / f z

lemma P2aHyp.Kf_nonneg (H : P2aHyp f ε C k) (z : Fin n → ℝ) : 0 ≤ p2a_Kf f z :=
  div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (H.fpos z).le

lemma P2aHyp.Kf_measurable (H : P2aHyp f ε C k) : Measurable (p2a_Kf f) := by
  unfold p2a_Kf
  exact (Finset.measurable_sum _ fun i _ => (H.measurable_pd i).pow_const 2).div
    H.cont.measurable

lemma P2aHyp.Kf_comb_le (H : P2aHyp f ε C k) (θ : ℝ) (x y : Fin n → ℝ) :
    |p2a_Kf f (Real.cos θ • x + Real.sin θ • y)| ≤
      n * (|C| * 3 ^ k) ^ 2 / ε * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k)) := by
  rw [abs_of_nonneg (H.Kf_nonneg _)]
  unfold p2a_Kf
  set z := Real.cos θ • x + Real.sin θ • y
  have hfz := H.ge z
  have hsum : ∑ i, pd f z i ^ 2 ≤ n * ((|C| * 3 ^ k) ^ 2 * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k))) := by
    have := p2a_abs_sum_le Finset.univ (fun i => pd f z i ^ 2)
      ((|C| * 3 ^ k) ^ 2 * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k))) (fun i _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := H.pd_comb_le θ x y i
        have h2 : pd f z i ^ 2 ≤ (|C| * 3 ^ k * (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine h2.trans (le_of_eq ?_)
        rw [mul_comm 2 k, pow_mul, pow_mul]; ring)
    simpa using (le_abs_self _).trans this
  rw [div_le_iff₀ (H.fpos z)]
  have hnn : 0 ≤ n * ((|C| * 3 ^ k) ^ 2 * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k))) := by
    positivity
  calc ∑ i, pd f z i ^ 2 ≤ n * ((|C| * 3 ^ k) ^ 2 * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k))) :=
        hsum
    _ = n * (|C| * 3 ^ k) ^ 2 / ε * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖y‖) ^ (2 * k)) * ε := by
        field_simp [H.pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hfz
        (mul_nonneg (div_nonneg (by positivity) H.pos.le) (by positivity))

lemma P2aHyp.Kf_comb_integrable (H : P2aHyp f ε C k) (θ : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      p2a_Kf f (Real.cos θ • p.1 + Real.sin θ • p.2)) ((γn n).prod (γn n)) :=
  p2a_intP _ ((H.Kf_measurable.comp (by fun_prop)).aestronglyMeasurable) _ _
    fun p => H.Kf_comb_le θ p.1 p.2

lemma P2aHyp.w_sq_le (H : P2aHyp f ε C k) (θ : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    p2a_w f θ x j ^ 2 ≤ p2a_u f θ x *
      ∫ y, pd f (Real.cos θ • x + Real.sin θ • y) j ^ 2 / f (Real.cos θ • x + Real.sin θ • y)
        ∂(γn n) := by
  unfold p2a_w p2a_u
  have hpm : Measurable fun y : Fin n → ℝ => pd f (Real.cos θ • x + Real.sin θ • y) j :=
    (H.measurable_pd j).comp (by fun_prop)
  refine p2a_cs _ _ ε H.pos (fun y => H.ge _) ?_ (H.integrable_comb θ x) ?_
  · exact p2a_int1 _ hpm.aestronglyMeasurable (|C| * 3 ^ k * (1 + ‖x‖) ^ k) k
      fun y => H.pd_comb_le θ x y j
  · refine p2a_int1 _ ((hpm.pow_const 2).div (H.cont.measurable.comp (by fun_prop))).aestronglyMeasurable
      ((|C| * 3 ^ k * (1 + ‖x‖) ^ k) ^ 2 / ε) (2 * k) fun y => ?_
    set z := Real.cos θ • x + Real.sin θ • y
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (H.fpos z).le), div_le_iff₀ (H.fpos z)]
    have h1 := H.pd_comb_le θ x y j
    have h2 : pd f z j ^ 2 ≤ (|C| * 3 ^ k * (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hfz := H.ge z
    calc pd f z j ^ 2 ≤ (|C| * 3 ^ k * (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k) ^ 2 := h2
      _ = (|C| * 3 ^ k * (1 + ‖x‖) ^ k) ^ 2 / ε * (1 + ‖y‖) ^ (2 * k) * ε := by
        rw [mul_comm 2 k, pow_mul]; field_simp [H.pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hfz
        (mul_nonneg (div_nonneg (by positivity) H.pos.le) (by positivity))

lemma P2aHyp.Q_le (H : P2aHyp f ε C k) (θ : ℝ) :
    ∫ x, ∑ j, p2a_w f θ x j ^ 2 / p2a_u f θ x ∂(γn n) ≤
      ∫ x, (∑ i, pd f x i ^ 2) / f x ∂(γn n) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hint := H.Kf_comb_integrable θ
  have step : ∀ x, ∑ j, p2a_w f θ x j ^ 2 / p2a_u f θ x ≤
      ∫ y, p2a_Kf f (Real.cos θ • x + Real.sin θ • y) ∂(γn n) := by
    intro x
    have hij : ∀ j, Integrable (fun y => pd f (Real.cos θ • x + Real.sin θ • y) j ^ 2 /
        f (Real.cos θ • x + Real.sin θ • y)) (γn n) := by
      intro j
      have hpm : Measurable fun y : Fin n → ℝ => pd f (Real.cos θ • x + Real.sin θ • y) j :=
        (H.measurable_pd j).comp (by fun_prop)
      refine p2a_int1 _ ((hpm.pow_const 2).div (H.cont.measurable.comp (by fun_prop))).aestronglyMeasurable
        (n * (|C| * 3 ^ k) ^ 2 / ε * (1 + ‖x‖) ^ (2 * k)) (2 * k) fun y => ?_
      set z := Real.cos θ • x + Real.sin θ • y
      have h1 := H.Kf_comb_le θ x y
      have h2 : pd f z j ^ 2 / f z ≤ p2a_Kf f z := by
        unfold p2a_Kf
        exact div_le_div_of_nonneg_right
          (Finset.single_le_sum (f := fun i => pd f z i ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ j)) (H.fpos z).le
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (H.fpos z).le)]
      rw [abs_of_nonneg (H.Kf_nonneg _)] at h1
      linarith
    have : ∫ y, p2a_Kf f (Real.cos θ • x + Real.sin θ • y) ∂(γn n) =
        ∑ j, ∫ y, pd f (Real.cos θ • x + Real.sin θ • y) j ^ 2 /
          f (Real.cos θ • x + Real.sin θ • y) ∂(γn n) := by
      rw [← integral_finsetSum _ fun j _ => hij j]
      unfold p2a_Kf; simp_rw [Finset.sum_div]
    rw [this]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_le_iff₀ (H.u_pos θ x), mul_comm]
    exact H.w_sq_le θ x j
  calc ∫ x, ∑ j, p2a_w f θ x j ^ 2 / p2a_u f θ x ∂(γn n)
      ≤ ∫ x, ∫ y, p2a_Kf f (Real.cos θ • x + Real.sin θ • y) ∂(γn n) ∂(γn n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => Finset.sum_nonneg fun j _ =>
            div_nonneg (sq_nonneg _) (H.u_pos θ x).le)
          hint.integral_prod_left (Eventually.of_forall step)
    _ = ∫ p, p2a_Kf f (Real.cos θ • p.1 + Real.sin θ • p.2) ∂((γn n).prod (γn n)) :=
        (integral_prod _ hint).symm
    _ = ∫ q, p2a_Kf f q.1 ∂((γn n).prod (γn n)) :=
        p2a_rot_integral (h := fun q => p2a_Kf f q.1) _ _ hcs
          ((H.Kf_measurable.comp measurable_fst).aestronglyMeasurable)
    _ = _ := by rw [integral_fun_fst]; simp [p2a_Kf]

end P2a5

section P2a6
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε C : ℝ} {k : ℕ}

lemma p2a_prod_bound (a b K1 K2 P Q : ℝ) (m : ℕ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK1 : 0 ≤ K1)
    (ha : |a| ≤ K1 * (P ^ m * Q ^ m)) (hb : |b| ≤ K2 * (P ^ m * Q ^ m)) :
    |a * b| ≤ K1 * K2 * (P ^ (2 * m) * Q ^ (2 * m)) := by
  rw [abs_mul, two_mul, pow_add, pow_add]
  calc |a| * |b| ≤ K1 * (P ^ m * Q ^ m) * (K2 * (P ^ m * Q ^ m)) :=
        mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hK1 (by positivity))
    _ = _ := by ring

lemma p2a_le_poly2 (x y : Fin n → ℝ) (m : ℕ) :
    (1 + ‖x‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m :=
  le_mul_of_one_le_right (by positivity) (p2a_one_le_pow _ (norm_nonneg y) m)

lemma p2a_le_poly2' (x y : Fin n → ℝ) (m : ℕ) :
    (1 + ‖y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m :=
  le_mul_of_one_le_left (by positivity) (p2a_one_le_pow _ (norm_nonneg x) m)

lemma p2a_coord_le (V : Fin n → ℝ) (j : Fin n) (U : Fin n → ℝ) (m : ℕ) :
    |V j| ≤ 1 * ((1 + ‖U‖) ^ (m + 1) * (1 + ‖V‖) ^ (m + 1)) := by
  rw [one_mul]
  have h1 : |V j| ≤ ‖V‖ := by
    have := norm_le_pi_norm V j; rwa [Real.norm_eq_abs] at this
  have h2 : ‖V‖ ≤ (1 + ‖V‖) ^ (m + 1) := by
    calc ‖V‖ ≤ 1 + ‖V‖ := by linarith
      _ = (1 + ‖V‖) ^ 1 := (pow_one _).symm
      _ ≤ _ := p2a_pow_mono _ (norm_nonneg V) (by omega)
  exact (h1.trans h2).trans (p2a_le_poly2' U V _)

lemma P2aHyp.Λd_eq (H : P2aHyp f ε C k) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    p2a_Λd f θ = -(Real.sin θ * Real.cos θ) *
      ∫ x, ∑ j, p2a_w f θ x j ^ 2 / p2a_u f θ x ∂(γn n) := by
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcabs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsabs : |-Real.sin θ| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one θ
  have hucont : Continuous (p2a_u f θ) := H.u_cont θ hsin
  have hupos : ∀ x, 0 < p2a_u f θ x := H.u_pos θ
  have hA1 : 0 ≤ p2a_Bu f C k + |Real.log ε| + 1 := by
    have := p2a_Bu_nonneg f C k; positivity
  have hD : 0 ≤ |C| * 3 ^ k := by positivity
  have hBd : 0 ≤ |C| * 3 ^ k * p2a_M n (k + 1) := mul_nonneg (by positivity) (p2a_M_nonneg _ _)
  have hε := H.pos
  -- measurability
  have mΨ : Measurable fun X => Real.log (p2a_u f θ X) + 1 :=
    (Real.measurable_log.comp hucont.measurable).add_const 1
  have mpdu : ∀ j, Measurable fun X => pd (p2a_u f θ) X j := fun j => by
    unfold pd; exact measurable_fderiv_apply_const ℝ _ _
  have mg : ∀ j, Measurable fun X => pd (p2a_u f θ) X j / p2a_u f θ X :=
    fun j => (mpdu j).div hucont.measurable
  have mrot2 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      Real.cos θ • q.1 + (-Real.sin θ) • q.2 := by fun_prop
  -- bounds
  have hXpow : ∀ U V : Fin n → ℝ, (1 + ‖Real.cos θ • U + (-Real.sin θ) • V‖) ^ (k + 1) ≤
      (1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1) :=
    fun U V => p2a_comb_pow' _ _ hcabs hsabs U V (k + 1)
  have hlogb : ∀ X, |Real.log (p2a_u f θ X) + 1| ≤
      (p2a_Bu f C k + |Real.log ε| + 1) * (1 + ‖X‖) ^ (k + 1) := fun X =>
    ((abs_add_le _ _).trans (by simp)).trans (H.abs_log_u_le θ X)
  have hΨb : ∀ U V : Fin n → ℝ,
      |Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1| ≤
        (p2a_Bu f C k + |Real.log ε| + 1) * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) :=
    fun U V => (hlogb _).trans (mul_le_mul_of_nonneg_left (hXpow U V) hA1)
  have hpdub : ∀ X j, |pd (p2a_u f θ) X j| ≤ |C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖X‖) ^ (k + 1) :=
    fun X j => by
      unfold pd
      have := (fderiv ℝ (p2a_u f θ) X).le_opNorm (Pi.single j 1)
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      calc ‖fderiv ℝ (p2a_u f θ) X‖ * ‖(Pi.single j (1:ℝ) : Fin n → ℝ)‖
          ≤ (|C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖X‖) ^ (k + 1)) * 1 :=
            mul_le_mul (H.fderiv_u_le θ hsin X) (p2a_norm_single_le j) (norm_nonneg _)
              (by positivity)
        _ = _ := mul_one _
  have hgb : ∀ U V : Fin n → ℝ, ∀ j,
      |pd (p2a_u f θ) (Real.cos θ • U + (-Real.sin θ) • V) j /
          p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)| ≤
        (|C| * 3 ^ k * p2a_M n (k + 1) / ε) * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) := by
    intro U V j
    set X := Real.cos θ • U + (-Real.sin θ) • V
    rw [abs_div, abs_of_pos (hupos X), div_le_iff₀ (hupos X)]
    have hu := H.u_ge θ X
    calc |pd (p2a_u f θ) X j| ≤ |C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖X‖) ^ (k + 1) := hpdub X j
      _ ≤ |C| * 3 ^ k * p2a_M n (k + 1) * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hXpow U V) hBd
      _ = |C| * 3 ^ k * p2a_M n (k + 1) / ε * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) * ε := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_nonneg (div_nonneg hBd hε.le) (by positivity))
  have hpdfb : ∀ U V : Fin n → ℝ, ∀ j,
      |pd f U j| ≤ |C| * 3 ^ k * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) := by
    intro U V j
    refine (H.pd_le U j).trans (mul_le_mul_of_nonneg_left ?_ hD)
    exact (p2a_pow_mono _ (norm_nonneg U) (Nat.le_succ k)).trans (p2a_le_poly2 U V _)
  have hfdb : ∀ U V : Fin n → ℝ,
      |fderiv ℝ f U V| ≤ |C| * 3 ^ k * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) := by
    intro U V
    refine (H.fderiv_apply_le U V).trans ?_
    have h2 : ‖V‖ ≤ 1 + ‖V‖ := by linarith
    calc |C| * 3 ^ k * (1 + ‖U‖) ^ k * ‖V‖ ≤ |C| * 3 ^ k * (1 + ‖U‖) ^ k * (1 + ‖V‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ |C| * 3 ^ k * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hD
          refine mul_le_mul (p2a_pow_mono _ (norm_nonneg U) (Nat.le_succ k)) ?_ (by positivity)
            (by positivity)
          calc 1 + ‖V‖ = (1 + ‖V‖) ^ 1 := (pow_one _).symm
            _ ≤ _ := p2a_pow_mono _ (norm_nonneg V) (by omega)
  -- S1: Λd as an integral over the product
  have hint1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Real.log (p2a_u f θ p.1) + 1) * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
        ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) ((γn n).prod (γn n)) := by
    refine p2a_intP _ ((mΨ.comp measurable_fst).mul (H.measurable_fderiv_apply.comp
      (by fun_prop : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)))).aestronglyMeasurable
      ((p2a_Bu f C k + |Real.log ε| + 1) * (|C| * 3 ^ k)) (2 * (k + 1)) fun p => ?_
    exact p2a_prod_bound _ _ _ _ _ _ (k + 1) (by positivity) (by positivity) hA1
      ((hlogb p.1).trans (mul_le_mul_of_nonneg_left (p2a_le_poly2 p.1 p.2 _) hA1))
      (by rw [← mul_assoc]; exact H.fderiv_comb_le θ p.1 p.2)
  have S1 : p2a_Λd f θ = ∫ p, (Real.log (p2a_u f θ p.1) + 1) *
      fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
        ((-Real.sin θ) • p.1 + Real.cos θ • p.2) ∂((γn n).prod (γn n)) := by
    rw [integral_prod _ hint1]; unfold p2a_Λd p2a_ud
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
  -- S2: rotate
  have hm2 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Real.log (p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) + 1) * fderiv ℝ f q.1 q.2 :=
    (mΨ.comp mrot2).mul H.measurable_fderiv_apply
  have S2 : ∫ p, (Real.log (p2a_u f θ p.1) + 1) *
      fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
        ((-Real.sin θ) • p.1 + Real.cos θ • p.2) ∂((γn n).prod (γn n)) =
      ∫ q, (Real.log (p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) + 1) *
        fderiv ℝ f q.1 q.2 ∂((γn n).prod (γn n)) := by
    rw [← p2a_rot_integral _ _ hcs _ hm2.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [p2a_rot_inv _ _ hcs]
  -- S3: expand the gradient
  have hint2 : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Real.log (p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) + 1) * fderiv ℝ f q.1 q.2)
      ((γn n).prod (γn n)) :=
    p2a_intP _ hm2.aestronglyMeasurable _ (2 * (k + 1)) fun q =>
      p2a_prod_bound _ _ _ _ _ _ (k + 1) (by positivity) (by positivity) hA1 (hΨb q.1 q.2)
        (hfdb q.1 q.2)
  have hiV : ∀ U : Fin n → ℝ, ∀ j, Integrable (fun V : Fin n → ℝ =>
      (Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) * V j) (γn n) :=
    fun U j => p2a_int1 _ ((mΨ.comp (by fun_prop)).mul (measurable_pi_apply j)).aestronglyMeasurable
      ((p2a_Bu f C k + |Real.log ε| + 1) * 1 * (1 + ‖U‖) ^ (2 * (k + 1))) (2 * (k + 1)) fun V =>
        (p2a_prod_bound _ _ _ _ _ _ (k + 1) (by positivity) (by positivity) hA1 (hΨb U V)
          (p2a_coord_le V j U k)).trans (le_of_eq (by ring))
  have S3 : ∫ q, (Real.log (p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) + 1) *
        fderiv ℝ f q.1 q.2 ∂((γn n).prod (γn n)) =
      ∫ U, ∑ j, pd f U j * ∫ V, (Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) *
        V j ∂(γn n) ∂(γn n) := by
    rw [integral_prod _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    calc ∫ V, (Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) *
          fderiv ℝ f U V ∂(γn n)
        = ∫ V, ∑ j, pd f U j * ((Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) *
            V j) ∂(γn n) := by
          refine integral_congr_ae (Eventually.of_forall fun V => ?_)
          dsimp only
          rw [p2a_clm_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold pd; ring
      _ = ∑ j, ∫ V, pd f U j * ((Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) *
            V j) ∂(γn n) := integral_finsetSum _ fun j _ => (hiV U j).const_mul _
      _ = _ := Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  -- S4: Stein
  have hstein : ∀ (U : Fin n → ℝ) (j : Fin n),
      ∫ V, (Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) * V j ∂(γn n) =
      ∫ V, -Real.sin θ * (pd (p2a_u f θ) (Real.cos θ • U + (-Real.sin θ) • V) j /
        p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) ∂(γn n) := by
    intro U j
    have hder : ∀ V : Fin n → ℝ, HasFDerivAt
        (fun V => Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1)
        ((p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V))⁻¹ •
          (p2a_uD f θ (Real.cos θ • U + (-Real.sin θ) • V)).comp
            ((-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))) V := by
      intro V
      have haff : HasFDerivAt (fun V : Fin n → ℝ => Real.cos θ • U + (-Real.sin θ) • V)
          ((-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) V :=
        ((hasFDerivAt_id V).const_smul (-Real.sin θ)).const_add _
      exact (((H.hasFDerivAt_u θ hsin _).comp V haff).log (hupos _).ne').add_const 1
    have hb : ∀ V : Fin n → ℝ,
        |Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1| ≤
          ((p2a_Bu f C k + |Real.log ε| + 1 + |C| * 3 ^ k * p2a_M n (k + 1) / ε) *
            (1 + ‖U‖) ^ (k + 1)) * (1 + ‖V‖) ^ (k + 1) := by
      intro V
      have : 0 ≤ |C| * 3 ^ k * p2a_M n (k + 1) / ε := div_nonneg hBd hε.le
      calc _ ≤ (p2a_Bu f C k + |Real.log ε| + 1) * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) :=
            hΨb U V
        _ ≤ (p2a_Bu f C k + |Real.log ε| + 1 + |C| * 3 ^ k * p2a_M n (k + 1) / ε) *
              ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have hbd : ∀ V : Fin n → ℝ,
        ‖fderiv ℝ (fun V => Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) + 1) V‖ ≤
          ((p2a_Bu f C k + |Real.log ε| + 1 + |C| * 3 ^ k * p2a_M n (k + 1) / ε) *
            (1 + ‖U‖) ^ (k + 1)) * (1 + ‖V‖) ^ (k + 1) := by
      intro V
      rw [(hder V).fderiv]
      set X := Real.cos θ • U + (-Real.sin θ) • V
      have hX : ε ≤ p2a_u f θ X := H.u_ge θ X
      have hid : ‖(-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |-Real.sin θ| * ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)‖ ≤ 1 * 1 :=
              mul_le_mul hsabs (ContinuousLinearMap.norm_id_le) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hL := H.uD_le θ X
      have hcomp := ContinuousLinearMap.opNorm_comp_le (p2a_uD f θ X)
        ((-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hupos X)]
      have h1 : ‖(p2a_uD f θ X).comp ((-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))‖ ≤
          |C| * 3 ^ k * p2a_M n (k + 1) * ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1)) := by
        refine hcomp.trans ?_
        calc ‖p2a_uD f θ X‖ * ‖(-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)‖
            ≤ (|C| * 3 ^ k * p2a_M n (k + 1) * (1 + ‖X‖) ^ (k + 1)) * 1 :=
              mul_le_mul hL hid (norm_nonneg _) (by positivity)
          _ ≤ _ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (hXpow U V) hBd
      have h2 : (p2a_u f θ X)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hX
      calc (p2a_u f θ X)⁻¹ *
            ‖(p2a_uD f θ X).comp ((-Real.sin θ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))‖
          ≤ ε⁻¹ * (|C| * 3 ^ k * p2a_M n (k + 1) *
              ((1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1))) :=
            mul_le_mul h2 h1 (norm_nonneg _) (inv_nonneg.2 hε.le)
        _ = (|C| * 3 ^ k * p2a_M n (k + 1) / ε) * (1 + ‖U‖) ^ (k + 1) * (1 + ‖V‖) ^ (k + 1) := by
            field_simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            linarith
    rw [stein n _ _ (k + 1) (fun V => (hder V).differentiableAt) hb hbd j]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [(hder V).fderiv]
    unfold pd
    rw [(H.hasFDerivAt_u θ hsin _).fderiv]
    simp
    ring
  -- S5: back to the product
  have hm3 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => ∑ j, pd f q.1 j *
      (pd (p2a_u f θ) (Real.cos θ • q.1 + (-Real.sin θ) • q.2) j /
        p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) :=
    Finset.measurable_sum _ fun j _ =>
      ((H.measurable_pd j).comp measurable_fst).mul ((mg j).comp mrot2)
  have hint3 : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => ∑ j, pd f q.1 j *
      (pd (p2a_u f θ) (Real.cos θ • q.1 + (-Real.sin θ) • q.2) j /
        p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2))) ((γn n).prod (γn n)) := by
    refine p2a_intP _ hm3.aestronglyMeasurable
      (n * (|C| * 3 ^ k * (|C| * 3 ^ k * p2a_M n (k + 1) / ε))) (2 * (k + 1)) fun q => ?_
    refine (p2a_abs_sum_le Finset.univ _ _ fun j _ => p2a_prod_bound _ _ _ _ _ _ (k + 1)
      (by positivity) (by positivity) hD (hpdfb q.1 q.2 j) (hgb q.1 q.2 j)).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin]; ring
  have hig : ∀ (U : Fin n → ℝ) (j : Fin n), Integrable (fun V : Fin n → ℝ =>
      pd (p2a_u f θ) (Real.cos θ • U + (-Real.sin θ) • V) j /
        p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V)) (γn n) :=
    fun U j => p2a_int1 _ ((mg j).comp (by fun_prop)).aestronglyMeasurable
      ((|C| * 3 ^ k * p2a_M n (k + 1) / ε) * (1 + ‖U‖) ^ (k + 1)) (k + 1) fun V =>
        (hgb U V j).trans (le_of_eq (by ring))
  have S5 : ∫ U, ∑ j, pd f U j * ∫ V, (Real.log (p2a_u f θ (Real.cos θ • U + (-Real.sin θ) • V))
        + 1) * V j ∂(γn n) ∂(γn n) =
      -Real.sin θ * ∫ q, ∑ j, pd f q.1 j *
        (pd (p2a_u f θ) (Real.cos θ • q.1 + (-Real.sin θ) • q.2) j /
          p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) ∂((γn n).prod (γn n)) := by
    rw [integral_prod _ hint3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    simp_rw [hstein U]
    rw [integral_finsetSum _ (fun j _ => (hig U j).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul]; ring
  -- S6: rotate back
  have S6 : ∫ q, ∑ j, pd f q.1 j *
        (pd (p2a_u f θ) (Real.cos θ • q.1 + (-Real.sin θ) • q.2) j /
          p2a_u f θ (Real.cos θ • q.1 + (-Real.sin θ) • q.2)) ∂((γn n).prod (γn n)) =
      ∫ p, ∑ j, pd f (Real.cos θ • p.1 + Real.sin θ • p.2) j *
        (pd (p2a_u f θ) p.1 j / p2a_u f θ p.1) ∂((γn n).prod (γn n)) := by
    rw [← p2a_rot_integral _ _ hcs _ hm3.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [p2a_rot_inv _ _ hcs]
  have hint4 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ j, pd f (Real.cos θ • p.1 + Real.sin θ • p.2) j *
        (pd (p2a_u f θ) p.1 j / p2a_u f θ p.1)) ((γn n).prod (γn n)) := by
    have := ((rot_measurePreserving n _ _ hcs).integrable_comp hm3.aestronglyMeasurable).2 hint3
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply]
    rw [p2a_rot_inv _ _ hcs]
  have hiy : ∀ (x : Fin n → ℝ) (j : Fin n), Integrable (fun y : Fin n → ℝ =>
      pd f (Real.cos θ • x + Real.sin θ • y) j) (γn n) :=
    fun x j => p2a_int1 _ ((H.measurable_pd j).comp (by fun_prop)).aestronglyMeasurable
      (|C| * 3 ^ k * (1 + ‖x‖) ^ k) k fun y => H.pd_comb_le θ x y j
  -- S7
  have S7 : ∫ p, ∑ j, pd f (Real.cos θ • p.1 + Real.sin θ • p.2) j *
        (pd (p2a_u f θ) p.1 j / p2a_u f θ p.1) ∂((γn n).prod (γn n)) =
      ∫ x, ∑ j, (pd (p2a_u f θ) x j / p2a_u f θ x) * p2a_w f θ x j ∂(γn n) := by
    rw [integral_prod _ hint4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_finsetSum _ (fun j _ => (hiy x j).mul_const _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold p2a_w; rw [integral_mul_const, mul_comm]
  -- S8
  have S8 : ∀ x, ∑ j, (pd (p2a_u f θ) x j / p2a_u f θ x) * p2a_w f θ x j =
      Real.cos θ * ∑ j, p2a_w f θ x j ^ 2 / p2a_u f θ x := by
    intro x; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H.pd_u θ hsin x j]; ring
  rw [S1, S2, S3, S5, S6, S7]
  simp_rw [S8]
  rw [integral_const_mul]; ring

end P2a6

/-! ## Interfaces (P2: log-Sobolev on `γn n`) -/

theorem ent_le_fisher {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε C : ℝ) (k : ℕ) (hε : 0 < ε)
    (hf0 : ∀ x, ε ≤ f x) (hf : PolyLip f C k) :
    ent (γn n) f ≤ (1 / 2) * ∫ x, (∑ i, pd f x i ^ 2) / f x ∂(γn n) := by
  have H : P2aHyp f ε C k := ⟨hε, hf0, hf⟩
  set K := ∫ x, (∑ i, pd f x i ^ 2) / f x ∂(γn n) with hK
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), -(Real.sin θ * Real.cos θ) * K ≤ p2a_Λd f θ := by
    intro θ hθ
    rw [H.Λd_eq θ hθ.1 hθ.2]
    have hsc : 0 ≤ Real.sin θ * Real.cos θ :=
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2]))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩)
    have := H.Q_le θ
    nlinarith
  have hmono : MonotoneOn (fun θ => p2a_Λ f θ - K / 2 * (Real.cos θ * Real.cos θ))
      (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun θ => p2a_Λd f θ -
      K / 2 * (-Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ)) (convex_Icc _ _) ?_ ?_ ?_
    · exact (H.Λ_cont.sub (continuous_const.mul
        (Real.continuous_cos.mul Real.continuous_cos))).continuousOn
    · intro θ hθ
      rw [interior_Icc] at hθ
      exact ((H.hasDerivAt_Λ θ hθ.1 (by linarith [Real.pi_pos, hθ.2])).sub
        (((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)).const_mul (K / 2))).hasDerivWithinAt
    · intro θ hθ
      rw [interior_Icc] at hθ
      have := hderiv θ hθ
      nlinarith
  have h0 := hmono ⟨le_refl _, by positivity⟩ ⟨by positivity, le_refl _⟩ (by positivity)
  simp only [Real.cos_zero, Real.cos_pi_div_two, H.Λ_zero, H.Λ_pi_div_two] at h0
  unfold ent
  linarith

/-! ## P3 helpers: lsi_core -/

theorem p3_abs_mul_log_le {u : ℝ} (hu : 0 ≤ u) : |u * Real.log u| ≤ 1 + u ^ 2 := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hpos
  have h2 : -Real.log u ≤ u⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [abs_mul, abs_of_pos hpos]
  have h3 : |Real.log u| ≤ u + u⁻¹ := by
    rw [abs_le]; constructor <;> nlinarith [inv_pos.mpr hpos]
  calc u * |Real.log u| ≤ u * (u + u⁻¹) := mul_le_mul_of_nonneg_left h3 hpos.le
    _ = 1 + u ^ 2 := by field_simp; ring

theorem p3_polyLip_lipOn {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C : ℝ} {k : ℕ}
    (hf : PolyLip f C k) (x : E) :
    LipschitzOnWith (Real.toNNReal (|C| * (3 + 2 * ‖x‖) ^ k)) f (Metric.ball x 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  rw [Metric.mem_ball, dist_eq_norm] at hy hz
  have hy' : ‖y‖ ≤ ‖x‖ + 1 := by have := norm_sub_norm_le y x; linarith
  have hz' : ‖z‖ ≤ ‖x‖ + 1 := by have := norm_sub_norm_le z x; linarith
  calc |f y - f z| ≤ C * (1 + ‖y‖ + ‖z‖) ^ k * ‖y - z‖ := hf y z
    _ ≤ |C| * (3 + 2 * ‖x‖) ^ k * ‖y - z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul (le_abs_self C) _ (by positivity) (abs_nonneg C)
      apply pow_le_pow_left₀ (by positivity); linarith

theorem p3_polyLip_continuous {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C : ℝ} {k : ℕ}
    (hf : PolyLip f C k) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  exact ((p3_polyLip_lipOn hf x).continuousOn).continuousAt (Metric.ball_mem_nhds x one_pos)

theorem p3_polyLip_bound {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C : ℝ} {k : ℕ}
    (hf : PolyLip f C k) (x : E) : |f x| ≤ (|f 0| + |C|) * (1 + ‖x‖) ^ (k + 1) := by
  have h := hf x 0
  simp only [norm_zero, add_zero, sub_zero] at h
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (k + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
  have h2 : C * (1 + ‖x‖) ^ k * ‖x‖ ≤ |C| * (1 + ‖x‖) ^ (k + 1) := by
    rw [pow_succ, ← mul_assoc]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      (by linarith) (norm_nonneg _) (by positivity)
  have h3 : |f x| ≤ |f 0| + |f x - f 0| := by
    have := abs_sub_abs_le_abs_sub (f x) (f 0); linarith
  nlinarith [abs_nonneg (f 0)]

theorem p3_fderiv_norm_le {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ} {k : ℕ} (hg : PolyLip g C k)
    (x : Fin n → ℝ) : ‖fderiv ℝ g x‖ ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k := by
  have := norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds x one_pos) (p3_polyLip_lipOn hg x)
  rw [Real.coe_toNNReal _ (by positivity)] at this
  refine this.trans ?_
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  apply pow_le_pow_left₀ (by positivity); nlinarith [norm_nonneg x]

theorem p3_pd_abs_le {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ} {k : ℕ} (hg : PolyLip g C k)
    (x : Fin n → ℝ) (i : Fin n) : |pd g x i| ≤ |C| * 3 ^ k * (1 + ‖x‖) ^ k := by
  unfold pd
  calc |fderiv ℝ g x (Pi.single i 1)| ≤ ‖fderiv ℝ g x‖ * ‖(Pi.single i (1:ℝ) : Fin n → ℝ)‖ :=
        (fderiv ℝ g x).le_opNorm _
    _ ≤ ‖fderiv ℝ g x‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Pi.norm_single]; simp
    _ ≤ _ := by rw [mul_one]; exact p3_fderiv_norm_le hg x

theorem p3_integrable_sum_pd_sq {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ} {k : ℕ}
    (hg : PolyLip g C k) : Integrable (fun x => ∑ i, pd g x i ^ 2) (γn n) := by
  refine Integrable.mono' ((integrable_poly n (2 * k)).const_mul
    ((n : ℝ) * (|C| * 3 ^ k) ^ 2)) ?_ (ae_of_all _ fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum; intro i _
    exact ((measurable_fderiv_apply_const ℝ g (Pi.single i 1))).pow_const 2
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∑ i, pd g x i ^ 2 ≤ ∑ _i : Fin n, (|C| * 3 ^ k * (1 + ‖x‖) ^ k) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (p3_pd_abs_le hg x i) 2
      _ = (n : ℝ) * (|C| * 3 ^ k) ^ 2 * (1 + ‖x‖) ^ (2 * k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem p3_ae_diff {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ} {k : ℕ} (hg : PolyLip g C k) :
    ∀ᵐ x ∂(γn n), DifferentiableAt ℝ g x := by
  have := ae_affine_of_ae_volume (ae_diff_of_polyLip g C k hg) 0 0 1 one_ne_zero
  simpa using this

theorem p3_ent_eps {n : ℕ} (g : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ) (hg : PolyLip g C k)
    (ε : ℝ) (hε : 0 < ε) :
    ent (γn n) (fun x => g x ^ 2 + ε) ≤ 2 * ∫ x, ∑ i, pd g x i ^ 2 ∂(γn n) := by
  set B := |g 0| + |C|
  have hB : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (k + 1) := p3_polyLip_bound hg
  have hpl : PolyLip (fun x => g x ^ 2 + ε) (2 * B * |C|) (2 * k + 1) := by
    intro x y
    have e1 : (g x ^ 2 + ε) - (g y ^ 2 + ε) = (g x + g y) * (g x - g y) := by ring
    rw [e1, abs_mul]
    have hxy1 : (1 + ‖x‖) ^ (k + 1) ≤ (1 + ‖x‖ + ‖y‖) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg y]) _
    have hxy2 : (1 + ‖y‖) ^ (k + 1) ≤ (1 + ‖x‖ + ‖y‖) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) _
    have hs : |g x + g y| ≤ 2 * B * (1 + ‖x‖ + ‖y‖) ^ (k + 1) := by
      have := abs_add_le (g x) (g y)
      have := hB x; have := hB y
      have hB0 : 0 ≤ B := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hxy1 hB0, mul_le_mul_of_nonneg_left hxy2 hB0]
    have hd : |g x - g y| ≤ |C| * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := by
      refine (hg x y).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    calc |g x + g y| * |g x - g y|
        ≤ (2 * B * (1 + ‖x‖ + ‖y‖) ^ (k + 1)) * (|C| * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖) :=
          mul_le_mul hs hd (abs_nonneg _) (by positivity)
      _ = 2 * B * |C| * (1 + ‖x‖ + ‖y‖) ^ (2 * k + 1) * ‖x - y‖ := by ring
  have hmain := ent_le_fisher (fun x => g x ^ 2 + ε) ε (2 * B * |C|) (2 * k + 1) hε
    (fun x => le_add_of_nonneg_left (sq_nonneg _)) hpl
  refine hmain.trans ?_
  have hint := p3_integrable_sum_pd_sq hg
  have hle : ∫ x, (∑ i, pd (fun x => g x ^ 2 + ε) x i ^ 2) / (g x ^ 2 + ε) ∂(γn n) ≤
      ∫ x, 4 * ∑ i, pd g x i ^ 2 ∂(γn n) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun x => div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (by positivity)
    · exact hint.const_mul 4
    · filter_upwards [p3_ae_diff hg] with x hx
      have hfd : HasFDerivAt (fun x => g x ^ 2 + ε) ((2 * g x) • fderiv ℝ g x) x := by
        have := (hx.hasFDerivAt.pow 2).add_const ε
        exact this.congr_fderiv (by congr 1; simp [two_smul]; ring)
      have hpd : ∀ i, pd (fun x => g x ^ 2 + ε) x i = 2 * g x * pd g x i := by
        intro i; unfold pd; rw [hfd.fderiv]; simp
      simp_rw [hpd]
      have e2 : ∑ i, (2 * g x * pd g x i) ^ 2 = 4 * g x ^ 2 * ∑ i, pd g x i ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [e2, div_le_iff₀ (by positivity)]
      have : 0 ≤ ∑ i, pd g x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
  rw [integral_const_mul] at hle
  linarith

theorem p3_lsi_core {n : ℕ} (g : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ) (hg : PolyLip g C k) :
    ent (γn n) (fun x => g x ^ 2) ≤ 2 * ∫ x, ∑ i, pd g x i ^ 2 ∂(γn n) := by
  set B := |g 0| + |C|
  have hB : ∀ x, |g x| ≤ B * (1 + ‖x‖) ^ (k + 1) := p3_polyLip_bound hg
  have hcont : Continuous g := p3_polyLip_continuous hg
  have hsq : ∀ x, g x ^ 2 ≤ B ^ 2 * (1 + ‖x‖) ^ (2 * k + 2) := by
    intro x
    have := pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    rw [sq_abs] at this
    calc g x ^ 2 ≤ (B * (1 + ‖x‖) ^ (k + 1)) ^ 2 := this
      _ = _ := by ring
  have hint2 : Integrable (fun x => g x ^ 2) (γn n) := by
    refine Integrable.mono' ((integrable_poly n (2 * k + 2)).const_mul (B ^ 2))
      (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x
  set εs : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεpos : ∀ m, 0 < εs m := fun m => by positivity
  have hεt : Tendsto εs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεle : ∀ m, εs m ≤ 1 := fun m => by
    simp only [εs]; rw [div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  -- first term
  have hT1 : Tendsto (fun m => ∫ x, (g x ^ 2 + εs m) * Real.log (g x ^ 2 + εs m) ∂(γn n))
      atTop (𝓝 (∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂(γn n))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ((B ^ 2 + 1) ^ 2 + 1) * (1 + ‖x‖) ^ (4 * k + 4)) (fun m => ?_)
      ((integrable_poly n (4 * k + 4)).const_mul _) (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (Real.continuous_mul_log.comp ((hcont.pow 2).add continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have h0 : 0 ≤ g x ^ 2 + εs m := by linarith [sq_nonneg (g x), hεpos m]
      refine (p3_abs_mul_log_le h0).trans ?_
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (2 * k + 2) := one_le_pow₀ (by linarith [norm_nonneg x])
      have h2 : g x ^ 2 + εs m ≤ (B ^ 2 + 1) * (1 + ‖x‖) ^ (2 * k + 2) := by
        nlinarith [hsq x, hεle m]
      have h3 : (g x ^ 2 + εs m) ^ 2 ≤ ((B ^ 2 + 1) * (1 + ‖x‖) ^ (2 * k + 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h2 2
      have h4 : ((1 + ‖x‖) ^ (2 * k + 2)) ^ 2 = (1 + ‖x‖) ^ (4 * k + 4) := by
        rw [← pow_mul]; ring_nf
      have h5 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (4 * k + 4) := one_le_pow₀ (by linarith [norm_nonneg x])
      rw [mul_pow, h4] at h3
      nlinarith
    · have : Tendsto (fun m => g x ^ 2 + εs m) atTop (𝓝 (g x ^ 2 + 0)) :=
        tendsto_const_nhds.add hεt
      rw [add_zero] at this
      exact (Real.continuous_mul_log.tendsto _).comp this
  have hI : ∀ m, ∫ x, (g x ^ 2 + εs m) ∂(γn n) = (∫ x, g x ^ 2 ∂(γn n)) + εs m := by
    intro m
    rw [integral_add hint2 (integrable_const _)]; simp
  have hT2 : Tendsto (fun m => (∫ x, (g x ^ 2 + εs m) ∂(γn n)) *
      Real.log (∫ x, (g x ^ 2 + εs m) ∂(γn n))) atTop
      (𝓝 ((∫ x, g x ^ 2 ∂(γn n)) * Real.log (∫ x, g x ^ 2 ∂(γn n)))) := by
    simp_rw [hI]
    have : Tendsto (fun m => (∫ x, g x ^ 2 ∂(γn n)) + εs m) atTop
        (𝓝 ((∫ x, g x ^ 2 ∂(γn n)) + 0)) := tendsto_const_nhds.add hεt
    rw [add_zero] at this
    exact (Real.continuous_mul_log.tendsto _).comp this
  have hlim : Tendsto (fun m => ent (γn n) (fun x => g x ^ 2 + εs m)) atTop
      (𝓝 (ent (γn n) (fun x => g x ^ 2))) := by
    unfold ent
    exact hT1.sub hT2
  exact le_of_tendsto' hlim fun m => p3_ent_eps g C k hg (εs m) (hεpos m)

theorem lsi_core {n : ℕ} (g : (Fin n → ℝ) → ℝ) (C : ℝ) (k : ℕ) (hg : PolyLip g C k) :
    ent (γn n) (fun x => g x ^ 2) ≤ 2 * ∫ x, ∑ i, pd g x i ^ 2 ∂(γn n) :=
  p3_lsi_core g C k hg

/-! ## Interfaces (P3: transfer to the slot law) -/

/-! ## P3 helpers: transfer to the slot law -/

section p3transfer

variable {r : ℕ} (N : Fin r → ℕ)

abbrev p3ι := (a : Fin r) × Fin (N a)

noncomputable abbrev p3n : ℕ := Fintype.card (p3ι N)

noncomputable def p3e : p3ι N ≃ Fin (p3n N) := Fintype.equivFin _

noncomputable def p3Lin : (Fin (p3n N) → ℝ) →ₗ[ℝ] ((a : Fin r) → Vec (N a)) where
  toFun w a := WithLp.toLp 2 (fun j => w (p3e N ⟨a, j⟩))
  map_add' w w' := by ext a j; simp
  map_smul' c w := by ext a j; simp

noncomputable def p3Ψ : (Fin (p3n N) → ℝ) →L[ℝ] ((a : Fin r) → Vec (N a)) :=
  LinearMap.toContinuousLinearMap (p3Lin N)

theorem p3Ψ_apply (w : Fin (p3n N) → ℝ) (a : Fin r) :
    p3Ψ N w a = WithLp.toLp 2 (fun j => w (p3e N ⟨a, j⟩)) := rfl

theorem p3_map : (γn (p3n N)).map (p3Ψ N) = slotLaw N := by
  have hA : (γn (p3n N)).map (fun w σ => w (p3e N σ)) =
      Measure.pi (fun _ : p3ι N => gaussianReal 0 1) := by
    have h := (measurePreserving_piCongrLeft (fun _ : p3ι N => gaussianReal 0 1)
      (p3e N).symm).map_eq
    have hc : ⇑(MeasurableEquiv.piCongrLeft (fun _ : p3ι N => ℝ) (p3e N).symm) =
        fun w σ => w (p3e N σ) := by
      funext w σ
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [hc] at h
    exact h
  have hB : (Measure.pi (fun _ : p3ι N => gaussianReal 0 1)).map
      (MeasurableEquiv.piCurry (fun (a : Fin r) (_ : Fin (N a)) => ℝ)) =
      Measure.pi (fun a : Fin r => Measure.pi (fun _ : Fin (N a) => gaussianReal 0 1)) := by
    have h := Measure.infinitePi_map_piCurry
      (X := fun (a : Fin r) (_ : Fin (N a)) => ℝ) (fun _ _ => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have hC : (Measure.pi (fun a : Fin r => Measure.pi (fun _ : Fin (N a) => gaussianReal 0 1))).map
      (fun z a => WithLp.toLp 2 (z a)) = slotLaw N := by
    have : ∀ a : Fin r, SigmaFinite ((Measure.pi (fun _ : Fin (N a) => gaussianReal 0 1)).map
        (WithLp.toLp 2)) := fun a => by
      rw [map_pi_eq_stdGaussian]; infer_instance
    rw [Measure.pi_map_pi (fun a => (PiLp.continuous_toLp 2 _).aemeasurable)]
    unfold slotLaw gaussVec
    congr 1; funext a
    exact map_pi_eq_stdGaussian
  have hcomp : ⇑(p3Ψ N) = (fun (z : (a : Fin r) → Fin (N a) → ℝ) a => WithLp.toLp 2 (z a)) ∘
      (MeasurableEquiv.piCurry (fun (a : Fin r) (_ : Fin (N a)) => ℝ)) ∘
      (fun (w : Fin (p3n N) → ℝ) σ => w (p3e N σ)) := by
    funext w; rfl
  have m1 : Measurable (fun (w : Fin (p3n N) → ℝ) (σ : p3ι N) => w (p3e N σ)) := by fun_prop
  have m3 : Measurable (fun (z : (a : Fin r) → Fin (N a) → ℝ) a => WithLp.toLp 2 (z a)) := by
    apply measurable_pi_lambda; intro a
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply a)
  rw [hcomp, ← hC, ← hB, ← hA, Measure.map_map m3 (MeasurableEquiv.measurable _),
    Measure.map_map (m3.comp (MeasurableEquiv.measurable _)) m1]
  rfl

theorem p3_sumsq (d : Fin (p3n N) → ℝ) : ∑ a, ‖p3Ψ N d a‖ ^ 2 = ∑ i, d i ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, p3Ψ_apply, Real.norm_eq_abs, sq_abs]
  rw [← (p3e N).sum_comp (fun i => d i ^ 2)]
  rw [Fintype.sum_sigma]

noncomputable def p3K : ℝ := ‖p3Ψ N‖ + 1

theorem p3K_ge_one : 1 ≤ p3K N := by unfold p3K; linarith [norm_nonneg (p3Ψ N)]

theorem p3_norm_le (w : Fin (p3n N) → ℝ) : ‖p3Ψ N w‖ ≤ p3K N * ‖w‖ :=
  (p3Ψ N).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (by unfold p3K; linarith)
    (norm_nonneg _))

theorem p3_one_add_le (w : Fin (p3n N) → ℝ) : 1 + ‖p3Ψ N w‖ ≤ p3K N * (1 + ‖w‖) := by
  have := p3_norm_le N w; have := p3K_ge_one N; nlinarith

end p3transfer

theorem p3_integrable_poly_slot {r : ℕ} (N : Fin r → ℕ) (k : ℕ) :
    Integrable (fun x : ((a : Fin r) → Vec (N a)) => (1 + ‖x‖) ^ k) (slotLaw N) := by
  rw [← p3_map N]
  rw [integrable_map_measure (by fun_prop) (p3Ψ N).continuous.aemeasurable]
  refine Integrable.mono' ((integrable_poly (p3n N) k).const_mul (p3K N ^ k)) (by fun_prop)
    (ae_of_all _ fun w => ?_)
  simp only [Function.comp, norm_pow, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (p3_one_add_le N w) k

theorem p3_grad_bound {r : ℕ} {N : Fin r → ℕ} (g ℓ : ((a : Fin r) → Vec (N a)) → ℝ)
    (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hslope : ∀ x v, ∀ η > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |g (x + t • v) - g x| ≤ (ℓ x * √(∑ a, ‖v a‖ ^ 2) + η) * |t|)
    (x : Fin (p3n N) → ℝ) :
    ∑ i, pd (fun w => g (p3Ψ N w)) x i ^ 2 ≤ ℓ (p3Ψ N x) ^ 2 := by
  set h : (Fin (p3n N) → ℝ) → ℝ := fun w => g (p3Ψ N w) with hh
  by_cases hd : DifferentiableAt ℝ h x
  swap
  · unfold pd; simp [fderiv_zero_of_not_differentiableAt hd, sq_nonneg]
  set L := fderiv ℝ h x
  have hdir : ∀ d : Fin (p3n N) → ℝ, |L d| ≤ ℓ (p3Ψ N x) * √(∑ i, d i ^ 2) := by
    intro d
    have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => h (x + t • d)) (L d) 0 := by
      have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
      exact this
    have hlim := (continuous_abs.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp hcomp)
    apply le_of_forall_pos_le_add
    intro η hη
    apply le_of_tendsto hlim
    have hev := hslope (p3Ψ N x) (p3Ψ N d) η hη
    rw [p3_sumsq] at hev
    have hev' := (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)) hev
    filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    simp only [Function.comp, slope_def_field, sub_zero, zero_smul, add_zero]
    have e1 : h (x + t • d) = g (p3Ψ N x + t • p3Ψ N d) := by
      simp [hh, map_add, map_smul]
    rw [e1, abs_div, div_le_iff₀ (abs_pos.mpr ht0')]
    exact ht
  set a : Fin (p3n N) → ℝ := fun i => L (Pi.single i 1)
  have hLa : L a = ∑ i, a i ^ 2 := by
    have : a = ∑ i, a i • (Pi.single i (1:ℝ) : Fin (p3n N) → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, sq]
  have hS := hdir a
  rw [hLa] at hS
  set S := ∑ i, a i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg hS0] at hS
  have hsq := Real.sq_sqrt hS0
  have hsn := Real.sqrt_nonneg S
  have hl0 := hℓ0 (p3Ψ N x)
  change S ≤ ℓ (p3Ψ N x) ^ 2
  by_cases hz : √S = 0
  · rw [hz] at hsq; nlinarith
  · have hpos : 0 < √S := lt_of_le_of_ne hsn (Ne.symm hz)
    have : √S ≤ ℓ (p3Ψ N x) := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith

theorem p3_lsi_slot {r : ℕ} {N : Fin r → ℕ} (g ℓ : ((a : Fin r) → Vec (N a)) → ℝ) (C : ℝ)
    (k : ℕ)
    (hg : PolyLip g C k) (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓb : ∀ x, ℓ x ≤ C * (1 + ‖x‖) ^ k)
    (hslope : ∀ x v, ∀ η > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |g (x + t • v) - g x| ≤ (ℓ x * √(∑ a, ‖v a‖ ^ 2) + η) * |t|) :
    ent (slotLaw N) (fun x => g x ^ 2) ≤ 2 * ∫ x, ℓ x ^ 2 ∂(slotLaw N) := by
  set Ψ := p3Ψ N
  set K := p3K N
  have hK1 : 1 ≤ K := p3K_ge_one N
  set h : (Fin (p3n N) → ℝ) → ℝ := fun w => g (Ψ w) with hh
  have hcont : Continuous g := p3_polyLip_continuous hg
  have hpl : PolyLip h (|C| * K ^ (k + 1)) k := by
    intro x y
    simp only [hh]
    refine (hg (Ψ x) (Ψ y)).trans ?_
    have h1 : 1 + ‖Ψ x‖ + ‖Ψ y‖ ≤ K * (1 + ‖x‖ + ‖y‖) := by
      have := p3_norm_le N x; have := p3_norm_le N y; nlinarith [norm_nonneg x, norm_nonneg y]
    have h2 : ‖Ψ x - Ψ y‖ ≤ K * ‖x - y‖ := by rw [← map_sub]; exact p3_norm_le N _
    calc C * (1 + ‖Ψ x‖ + ‖Ψ y‖) ^ k * ‖Ψ x - Ψ y‖
        ≤ |C| * (K * (1 + ‖x‖ + ‖y‖)) ^ k * (K * ‖x - y‖) := by
          apply mul_le_mul _ h2 (norm_nonneg _) (by positivity)
          exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h1 k)
            (by positivity) (abs_nonneg C)
      _ = |C| * K ^ (k + 1) * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := by rw [mul_pow]; ring
  have hcore := lsi_core h (|C| * K ^ (k + 1)) k hpl
  have hent : ent (slotLaw N) (fun x => g x ^ 2) = ent (γn (p3n N)) (fun x => h x ^ 2) := by
    rw [← p3_map N]; unfold ent
    have hm : AEMeasurable Ψ (γn (p3n N)) := Ψ.continuous.aemeasurable
    have e1 : ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂((γn (p3n N)).map Ψ) =
        ∫ w, h w ^ 2 * Real.log (h w ^ 2) ∂(γn (p3n N)) :=
      integral_map hm (by
        have := (Real.continuous_mul_log.comp (hcont.pow 2)).aestronglyMeasurable
          (μ := (γn (p3n N)).map Ψ)
        exact this)
    have e2 : ∫ x, g x ^ 2 ∂((γn (p3n N)).map Ψ) = ∫ w, h w ^ 2 ∂(γn (p3n N)) :=
      integral_map hm (hcont.pow 2).aestronglyMeasurable
    beta_reduce
    rw [e1, e2]
  have hℓint : ∫ x, ℓ x ^ 2 ∂(slotLaw N) = ∫ w, ℓ (Ψ w) ^ 2 ∂(γn (p3n N)) := by
    rw [← p3_map N]
    exact integral_map Ψ.continuous.aemeasurable (hℓm.pow_const 2).aestronglyMeasurable
  rw [hent, hℓint]
  refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine Integrable.mono' ((integrable_poly (p3n N) (2 * k)).const_mul (C ^ 2 * K ^ (2 * k)))
      ((hℓm.comp Ψ.continuous.measurable).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := hℓb (Ψ w)
    have h0 := hℓ0 (Ψ w)
    have h2 : (1 + ‖Ψ w‖) ^ k ≤ (K * (1 + ‖w‖)) ^ k :=
      pow_le_pow_left₀ (by positivity) (p3_one_add_le N w) k
    have hC : 0 ≤ C * (1 + ‖Ψ w‖) ^ k := h0.trans h1
    have hC0 : 0 ≤ C := by
      by_contra hc; push Not at hc
      have : 0 < (1 + ‖Ψ w‖) ^ k := by positivity
      nlinarith
    have h3 : ℓ (Ψ w) ≤ C * (K * (1 + ‖w‖)) ^ k := h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
    have h4 := pow_le_pow_left₀ h0 h3 2
    calc ℓ (Ψ w) ^ 2 ≤ (C * (K * (1 + ‖w‖)) ^ k) ^ 2 := h4
      _ = C ^ 2 * K ^ (2 * k) * (1 + ‖w‖) ^ (2 * k) := by rw [mul_pow K (1 + ‖w‖) k]; ring
  · exact ae_of_all _ fun x => p3_grad_bound g ℓ hℓ0 hslope x

theorem integrable_poly_slot {r : ℕ} (N : Fin r → ℕ) (k : ℕ) :
    Integrable (fun x : ((a : Fin r) → Vec (N a)) => (1 + ‖x‖) ^ k) (slotLaw N) :=
  p3_integrable_poly_slot N k

theorem lsi_slot {r : ℕ} {N : Fin r → ℕ} (g ℓ : ((a : Fin r) → Vec (N a)) → ℝ) (C : ℝ) (k : ℕ)
    (hg : PolyLip g C k) (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓb : ∀ x, ℓ x ≤ C * (1 + ‖x‖) ^ k)
    (hslope : ∀ x v, ∀ η > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |g (x + t • v) - g x| ≤ (ℓ x * √(∑ a, ‖v a‖ ^ 2) + η) * |t|) :
    ent (slotLaw N) (fun x => g x ^ 2) ≤ 2 * ∫ x, ℓ x ^ 2 ∂(slotLaw N) :=
  p3_lsi_slot g ℓ C k hg hℓm hℓ0 hℓb hslope

/-! ## P4: the functions `φ_T` (proofs) -/

theorem p4_evalT_abs_le {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (y : (a : Fin r) → Vec (N a)) :
    |evalT A y| ≤ hsNorm A * ∏ a, ‖y a‖ := by
  unfold evalT hsNorm
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (fun idx => ∏ a, y a (idx a))
  have h2 : ∑ idx : ((a : Fin r) → Fin (N a)), (∏ a, y a (idx a)) ^ 2 = ∏ a, ‖y a‖ ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, Fintype.prod_sum, ← Finset.prod_pow]
  rw [h2, Finset.prod_pow] at h1
  have h3 : |∑ idx, A idx * ∏ a, y a (idx a)| ≤ √((∑ idx, A idx ^ 2) * (∏ a, ‖y a‖) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sqrt_sq (Finset.prod_nonneg (fun _ _ => norm_nonneg _))] at h3
  simpa [Real.norm_eq_abs, sq_abs] using h3


theorem p4_prod_mix_le {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r))
    (x G : (a : Fin r) → Vec (N a)) (hx : ∀ a ∈ T, ‖x a‖ ≤ 1) :
    ∏ a, ‖(fun a => if a ∈ T then x a else G a) a‖ ≤ ∏ a, (if a ∈ T then 1 else ‖G a‖) := by
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro a _
  by_cases h : a ∈ T <;> simp [h, hx]

theorem p4_bdd {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) :
    BddAbove {t : ℝ | ∃ x : (a : Fin r) → Vec (N a), (∀ a ∈ T, ‖x a‖ ≤ 1) ∧
      t = |evalT A (fun a => if a ∈ T then x a else G a)|} := by
  refine ⟨hsNorm A * ∏ a, (if a ∈ T then 1 else ‖G a‖), ?_⟩
  rintro t ⟨x, hx, rfl⟩
  exact (p4_evalT_abs_le A _).trans (mul_le_mul_of_nonneg_left (p4_prod_mix_le T x G hx)
    (Real.sqrt_nonneg _))

theorem p4_le_partialSup {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G x : (a : Fin r) → Vec (N a)) (hx : ∀ a ∈ T, ‖x a‖ ≤ 1) :
    |evalT A (fun a => if a ∈ T then x a else G a)| ≤ partialSup A T G :=
  le_csSup (p4_bdd A T G) ⟨x, hx, rfl⟩

theorem p4_partialSup_le {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) (c : ℝ)
    (h : ∀ x : (a : Fin r) → Vec (N a), (∀ a ∈ T, ‖x a‖ ≤ 1) →
      |evalT A (fun a => if a ∈ T then x a else G a)| ≤ c) :
    partialSup A T G ≤ c := by
  unfold partialSup
  refine csSup_le ⟨_, (0 : (a : Fin r) → Vec (N a)), fun a _ => by simp, rfl⟩ ?_
  rintro t ⟨x, hx, rfl⟩
  exact h x hx

theorem partialSup_nonneg {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) : 0 ≤ partialSup A T G :=
  (abs_nonneg _).trans (p4_le_partialSup A T G 0 (fun a _ => by simp))

theorem partialSup_bound {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) :
    ∃ C, ∀ G, partialSup A T G ≤ C * (1 + ‖G‖) ^ r := by
  refine ⟨hsNorm A, fun G => p4_partialSup_le A T G _ (fun x hx => ?_)⟩
  refine (p4_evalT_abs_le A _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (p4_prod_mix_le T x G hx).trans ?_
  calc ∏ a, (if a ∈ T then 1 else ‖G a‖) ≤ ∏ _a : Fin r, (1 + ‖G‖) := by
        apply Finset.prod_le_prod (fun a _ => by split_ifs <;> positivity)
        intro a _
        split_ifs
        · linarith [norm_nonneg G]
        · linarith [norm_le_pi_norm G a]
    _ = (1 + ‖G‖) ^ r := by simp


theorem p4_prod_ite_eq {r : ℕ} (S : Finset (Fin r)) (f g : Fin r → ℝ) :
    ∏ a, (if a ∈ S then f a else g a) = (∏ a ∈ S, f a) * ∏ a ∈ Finset.univ \ S, g a := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext a; simp
  · congr 1; ext a; simp

theorem p4_eval_add {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (y d : (a : Fin r) → Vec (N a)) :
    evalT A (y + d) = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
      evalT A (fun a => if a ∈ S then d a else y a) := by
  unfold evalT
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have : ∏ a, (y + d) a (idx a) = ∏ a, (d a (idx a) + y a (idx a)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [add_comm]
  rw [this, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← p4_prod_ite_eq]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : a ∈ S <;> simp [h]

theorem p4_eval_smul {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (S : Finset (Fin r)) (c : ℝ)
    (W y : (a : Fin r) → Vec (N a)) :
    evalT A (fun a => if a ∈ S then c • W a else y a) =
      c ^ S.card * evalT A (fun a => if a ∈ S then W a else y a) := by
  unfold evalT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have h1 : ∏ a, (if a ∈ S then c • W a else y a) (idx a) =
      ∏ a, (if a ∈ S then c * W a (idx a) else y a (idx a)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have h2 : ∏ a, (if a ∈ S then W a else y a) (idx a) =
      ∏ a, (if a ∈ S then W a (idx a) else y a (idx a)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [h1, h2, p4_prod_ite_eq, p4_prod_ite_eq, Finset.prod_mul_distrib, Finset.prod_const]
  ring


theorem p4_prod_le {r : ℕ} (c : Fin r → ℝ) (hc0 : ∀ a, 0 ≤ c a) (B δ : ℝ) (hB : 1 ≤ B)
    (hc : ∀ a, c a ≤ B) (a₀ : Fin r) (h0 : c a₀ ≤ δ) : ∏ a, c a ≤ δ * B ^ r := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
  have hδ : 0 ≤ δ := (hc0 a₀).trans h0
  have h1 : ∏ a ∈ Finset.univ.erase a₀, c a ≤ B ^ r := by
    calc ∏ a ∈ Finset.univ.erase a₀, c a ≤ ∏ _a ∈ Finset.univ.erase a₀, B :=
          Finset.prod_le_prod (fun a _ => hc0 a) (fun a _ => hc a)
      _ = B ^ (r - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      _ ≤ B ^ r := pow_le_pow_right₀ hB (Nat.sub_le r 1)
  exact mul_le_mul h0 h1 (Finset.prod_nonneg fun a _ => hc0 a) hδ

theorem p4_diff_bound {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G G' x : (a : Fin r) → Vec (N a)) (hx : ∀ a ∈ T, ‖x a‖ ≤ 1) :
    |evalT A (fun a => if a ∈ T then x a else G' a) -
        evalT A (fun a => if a ∈ T then x a else G a)| ≤
      2 ^ r * hsNorm A * (1 + ‖G‖ + ‖G'‖) ^ r * ‖G' - G‖ := by
  set y : (a : Fin r) → Vec (N a) := fun a => if a ∈ T then x a else G a with hy
  set D : (a : Fin r) → Vec (N a) := fun a => if a ∈ T then 0 else G' a - G a with hD
  set B := 1 + ‖G‖ + ‖G'‖ with hBdef
  have hB : 1 ≤ B := by rw [hBdef]; linarith [norm_nonneg G, norm_nonneg G']
  have hsplit : (fun a => if a ∈ T then x a else G' a) = y + D := by
    funext a; by_cases h : a ∈ T <;> simp [hy, hD, h]
  rw [hsplit, p4_eval_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have hempty : (fun a => if a ∈ (∅ : Finset (Fin r)) then D a else y a) = y := by
    funext a; simp
  rw [hempty, add_sub_cancel_left]
  have hyb : ∀ a, ‖y a‖ ≤ B := by
    intro a; by_cases h : a ∈ T
    · simp only [hy, h, if_true]; linarith [hx a h, norm_nonneg G, norm_nonneg G']
    · simp only [hy, h, if_false]; linarith [norm_le_pi_norm G a, norm_nonneg G']
  have hDb : ∀ a, ‖D a‖ ≤ ‖G' - G‖ := by
    intro a; by_cases h : a ∈ T
    · simp [hD, h]
    · simp only [hD, h, if_false]; exact norm_le_pi_norm (G' - G) a
  have hDB : ‖G' - G‖ ≤ B := by
    rw [hBdef]; linarith [norm_sub_le G' G]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅,
      |evalT A (fun a => if a ∈ S then D a else y a)| ≤ hsNorm A * (‖G' - G‖ * B ^ r) := by
    intro S hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    obtain ⟨a₀, ha₀⟩ := hSne
    refine (p4_evalT_abs_le A _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine p4_prod_le _ (fun _ => norm_nonneg _) B _ hB ?_ a₀ ?_
    · intro a; by_cases h : a ∈ S
      · simp only [h, if_true]; exact (hDb a).trans hDB
      · simp only [h, if_false]; exact hyb a
    · simp only [ha₀, if_true]; exact hDb a₀
  calc |∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅,
        evalT A (fun a => if a ∈ S then D a else y a)|
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅,
        |evalT A (fun a => if a ∈ S then D a else y a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅, hsNorm A * (‖G' - G‖ * B ^ r) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, hsNorm A * (‖G' - G‖ * B ^ r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)))
    _ = 2 ^ r * hsNorm A * B ^ r * ‖G' - G‖ := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
        simp; ring

theorem partialSup_polyLip {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) :
    ∃ C, PolyLip (partialSup A T) C r := by
  refine ⟨2 ^ r * hsNorm A, fun G G' => ?_⟩
  have key : ∀ G G' : (a : Fin r) → Vec (N a), partialSup A T G' ≤
      partialSup A T G + 2 ^ r * hsNorm A * (1 + ‖G‖ + ‖G'‖) ^ r * ‖G' - G‖ := by
    intro G G'
    refine p4_partialSup_le A T G' _ (fun x hx => ?_)
    have h1 := p4_diff_bound A T G G' x hx
    have h2 := p4_le_partialSup A T G x hx
    have h3 := abs_sub_abs_le_abs_sub (evalT A (fun a => if a ∈ T then x a else G' a))
      (evalT A (fun a => if a ∈ T then x a else G a))
    linarith
  have e : (1 + ‖G'‖ + ‖G‖) = (1 + ‖G‖ + ‖G'‖) := by ring
  have h1 := key G' G
  have h2 := key G G'
  rw [e] at h1
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor <;> linarith


theorem p4_eval_zero_slot {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (z : (a : Fin r) → Vec (N a))
    (b : Fin r) (hb : z b = 0) : evalT A z = 0 := by
  unfold evalT
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb]), mul_zero]

/-- The first-order term in slot `b ∉ T` is controlled by `φ_{T ∪ {b}}`. -/
theorem p4_first_order {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G x v : (a : Fin r) → Vec (N a)) (hx : ∀ a ∈ T, ‖x a‖ ≤ 1) (b : Fin r) (hb : b ∉ T) :
    |evalT A (fun a => if a ∈ ({b} : Finset (Fin r)) then v a
        else (fun a => if a ∈ T then x a else G a) a)| ≤
      partialSup A (insert b T) G * ‖v b‖ := by
  by_cases hv : v b = 0
  · rw [p4_eval_zero_slot A _ b (by simp [hv])]; simp [hv]
  have hvpos : 0 < ‖v b‖ := norm_pos_iff.mpr hv
  set x' : (a : Fin r) → Vec (N a) := Function.update x b (‖v b‖⁻¹ • v b) with hx'
  have hfeas : ∀ a ∈ insert b T, ‖x' a‖ ≤ 1 := by
    intro a ha
    by_cases hab : a = b
    · subst hab; rw [hx', Function.update_self, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvpos.ne']
    · rw [hx', Function.update_of_ne hab]
      exact hx a (by simpa [hab] using ha)
  have heq : (fun a => if a ∈ ({b} : Finset (Fin r)) then v a
        else (fun a => if a ∈ T then x a else G a) a) =
      (fun a => if a ∈ ({b} : Finset (Fin r)) then ‖v b‖ • x' a
        else (fun a => if a ∈ insert b T then x' a else G a) a) := by
    funext a
    by_cases hab : a = b
    · subst hab; simp only [Finset.mem_singleton, if_true, hx', Function.update_self, smul_smul,
        mul_inv_cancel₀ hvpos.ne', one_smul]
    · by_cases haT : a ∈ T <;> simp [hab, haT, hx', Function.update_of_ne hab]
  rw [heq, p4_eval_smul]
  have heq2 : (fun a => if a ∈ ({b} : Finset (Fin r)) then x' a
        else (fun a => if a ∈ insert b T then x' a else G a) a) =
      (fun a => if a ∈ insert b T then x' a else G a) := by
    funext a; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [heq2, Finset.card_singleton, pow_one, abs_mul, abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (p4_le_partialSup A (insert b T) G x' hfeas) (norm_nonneg _)

theorem p4_slope_pt {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G v x : (a : Fin r) → Vec (N a)) (hx : ∀ a ∈ T, ‖x a‖ ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    |evalT A (fun a => if a ∈ T then x a else (G + t • v) a) -
        evalT A (fun a => if a ∈ T then x a else G a)| ≤
      |t| * (√(∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G ^ 2) *
          √(∑ a, ‖v a‖ ^ 2)) +
        t ^ 2 * (2 ^ r * (hsNorm A * (1 + ‖G‖ + ‖v‖) ^ r)) := by
  set y : (a : Fin r) → Vec (N a) := fun a => if a ∈ T then x a else G a with hy
  set V : (a : Fin r) → Vec (N a) := fun a => if a ∈ T then 0 else v a with hV
  set B := 1 + ‖G‖ + ‖v‖ with hBdef
  have hB : 1 ≤ B := by rw [hBdef]; linarith [norm_nonneg G, norm_nonneg v]
  set E : Finset (Fin r) → ℝ := fun S => evalT A (fun a => if a ∈ S then V a else y a) with hE
  have hsplit : (fun a => if a ∈ T then x a else (G + t • v) a) = y + t • V := by
    funext a; by_cases h : a ∈ T <;> simp [hy, hV, h]
  have hexp : evalT A (fun a => if a ∈ T then x a else (G + t • v) a) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, t ^ S.card * E S := by
    rw [hsplit, p4_eval_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hE, ← p4_eval_smul]
    rfl
  rw [hexp, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  have hE0 : E ∅ = evalT A y := by simp [hE]
  rw [Finset.card_empty, pow_zero, one_mul, hE0, add_sub_cancel_left]
  set P' := (Finset.univ : Finset (Fin r)).powerset.erase ∅ with hP'
  have hEb : ∀ S, |E S| ≤ hsNorm A * B ^ r := by
    intro S
    refine (p4_evalT_abs_le A _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc ∏ a, ‖(fun a => if a ∈ S then V a else y a) a‖ ≤ ∏ _a : Fin r, B := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => ?_
          by_cases hS : a ∈ S
          · simp only [hS, if_true, hV]
            by_cases h : a ∈ T
            · simp only [h, if_true, norm_zero]; linarith
            · simp only [h, if_false]
              linarith [norm_le_pi_norm v a, norm_nonneg G]
          · simp only [hS, if_false, hy]
            by_cases h : a ∈ T
            · simp only [h, if_true]; linarith [hx a h, norm_nonneg G, norm_nonneg v]
            · simp only [h, if_false]; linarith [norm_le_pi_norm G a, norm_nonneg v]
      _ = B ^ r := by simp
  have hdecomp : ∀ S ∈ P', t ^ S.card * E S =
      (if S.card = 1 then t * E S else 0) + (if S.card = 1 then 0 else t ^ S.card * E S) := by
    intro S _; split_ifs with h
    · rw [h, pow_one, add_zero]
    · rw [zero_add]
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
  -- first-order part
  have hfirst : |∑ S ∈ P', (if S.card = 1 then t * E S else 0)| ≤
      |t| * (√(∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G ^ 2) *
          √(∑ a, ‖v a‖ ^ 2)) := by
    rw [← Finset.sum_filter]
    have hfil : P'.filter (fun S => S.card = 1) =
        (Finset.univ : Finset (Fin r)).map ⟨singleton, Finset.singleton_injective⟩ := by
      rw [← Finset.powersetCard_one]
      ext S
      simp only [hP', Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, and_true]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; refine ⟨?_, h⟩; rintro rfl; simp at h
    rw [hfil, Finset.sum_map, ← Finset.mul_sum, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [Function.Embedding.coeFn_mk]
    have hzero : ∀ b ∈ (Finset.univ : Finset (Fin r)), b ∉ Finset.univ \ T → E {b} = 0 := by
      intro b _ hb
      have hbT : b ∈ T := by simpa using hb
      exact p4_eval_zero_slot A _ b (by simp [hV, hbT])
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ T)) hzero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b ∈ Finset.univ \ T, |E {b}|
        ≤ ∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G * ‖v b‖ := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
          have := p4_first_order A T G x v hx b hbT
          have heqE : E {b} = evalT A (fun a => if a ∈ ({b} : Finset (Fin r)) then v a
              else (fun a => if a ∈ T then x a else G a) a) := by
            simp only [hE]
            congr 1; funext a
            by_cases hab : a = b
            · subst hab; simp [hV, hbT]
            · simp [hab, hy]
          rw [heqE]; exact this
      _ ≤ √(∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G ^ 2) *
            √(∑ b ∈ Finset.univ \ T, ‖v b‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
  have hsecond : |∑ S ∈ P', (if S.card = 1 then 0 else t ^ S.card * E S)| ≤
      t ^ 2 * (2 ^ r * (hsNorm A * B ^ r)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hK0 : 0 ≤ hsNorm A * B ^ r := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
    calc ∑ S ∈ P', |if S.card = 1 then 0 else t ^ S.card * E S|
        ≤ ∑ S ∈ P', t ^ 2 * (hsNorm A * B ^ r) := by
          refine Finset.sum_le_sum fun S hS => ?_
          split_ifs with h1
          · simp only [abs_zero]; positivity
          · have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
            have hc : 2 ≤ S.card := by
              have : S.card ≠ 0 := by simpa [Finset.card_eq_zero] using hne
              omega
            rw [abs_mul, abs_pow]
            have hpow : |t| ^ S.card ≤ |t| ^ 2 :=
              pow_le_pow_of_le_one (abs_nonneg _) ht hc
            rw [← sq_abs t]
            exact mul_le_mul hpow (hEb S) (abs_nonneg _) (by positivity)
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, t ^ 2 * (hsNorm A * B ^ r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
      _ = t ^ 2 * (2 ^ r * (hsNorm A * B ^ r)) := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
          simp; ring
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)


theorem partialSup_slope {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G v : (a : Fin r) → Vec (N a)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |partialSup A T (G + t • v) - partialSup A T G| ≤
      (√(∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G ^ 2) * √(∑ a, ‖v a‖ ^ 2) + η) * |t| := by
  set L := √(∑ b ∈ Finset.univ \ T, partialSup A (insert b T) G ^ 2) * √(∑ a, ‖v a‖ ^ 2)
  set K1 := 2 ^ r * (hsNorm A * (1 + ‖G‖ + ‖v‖) ^ r) with hK1
  have hK1 : 0 ≤ K1 := mul_nonneg (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith [norm_nonneg G, norm_nonneg v]) _))
  set δ := min 1 (η / (K1 + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hη (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_left _ _)).le
  have ht2 : |t| * K1 ≤ η := by
    have h1 : |t| ≤ η / (K1 + 1) := (lt_of_lt_of_le ht (min_le_right _ _)).le
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith [abs_nonneg t]
  have hquad : t ^ 2 * K1 ≤ η * |t| := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have key : ∀ x : (a : Fin r) → Vec (N a), (∀ a ∈ T, ‖x a‖ ≤ 1) →
      |evalT A (fun a => if a ∈ T then x a else (G + t • v) a) -
        evalT A (fun a => if a ∈ T then x a else G a)| ≤ (L + η) * |t| := by
    intro x hx
    have := p4_slope_pt A T G v x hx t ht1
    nlinarith [abs_nonneg t]
  rw [abs_le]
  constructor
  · have : partialSup A T G ≤ partialSup A T (G + t • v) + (L + η) * |t| := by
      refine p4_partialSup_le A T G _ (fun x hx => ?_)
      have h1 := key x hx
      have h2 := p4_le_partialSup A T (G + t • v) x hx
      have h3 := abs_sub_abs_le_abs_sub (evalT A (fun a => if a ∈ T then x a else G a))
        (evalT A (fun a => if a ∈ T then x a else (G + t • v) a))
      rw [abs_sub_comm] at h3
      linarith
    linarith
  · have : partialSup A T (G + t • v) ≤ partialSup A T G + (L + η) * |t| := by
      refine p4_partialSup_le A T (G + t • v) _ (fun x hx => ?_)
      have h1 := key x hx
      have h2 := p4_le_partialSup A T G x hx
      have h3 := abs_sub_abs_le_abs_sub (evalT A (fun a => if a ∈ T then x a else (G + t • v) a))
        (evalT A (fun a => if a ∈ T then x a else G a))
      linarith
    linarith

abbrev p4_IT {r : ℕ} (N : Fin r → ℕ) (T : Finset (Fin r)) := (a : {a : Fin r // a ∈ T}) → Fin (N a)
abbrev p4_IC {r : ℕ} (N : Fin r → ℕ) (T : Finset (Fin r)) := (a : {a : Fin r // a ∉ T}) → Fin (N a)

def p4_e {r : ℕ} (N : Fin r → ℕ) (T : Finset (Fin r)) :
    ((a : Fin r) → Fin (N a)) ≃ p4_IT N T × p4_IC N T :=
  Equiv.piEquivPiSubtypeProd (fun a => a ∈ T) (fun a => Fin (N a))

noncomputable def p4_B {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) (j : p4_IT N T) : ℝ :=
  ∑ k : p4_IC N T, A ((p4_e N T).symm (j, k)) * ∏ a : {a : Fin r // a ∉ T}, G a (k a)

theorem p4_eval_split {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (x G : (a : Fin r) → Vec (N a)) :
    evalT A (fun a => if a ∈ T then x a else G a) =
      ∑ j : p4_IT N T, (∏ a : {a : Fin r // a ∈ T}, x a (j a)) * p4_B A T G j := by
  unfold evalT p4_B
  rw [← Equiv.sum_comp (p4_e N T).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ T)]
  have h1 : ∀ a : {a : Fin r // a ∈ T},
      (if (a : Fin r) ∈ T then x a else G a) ((p4_e N T).symm (j, k) a) = x a (j a) := by
    intro a
    simp [p4_e, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
  have h2 : ∀ a : {a : Fin r // a ∉ T},
      (if (a : Fin r) ∈ T then x a else G a) ((p4_e N T).symm (j, k) a) = G a (k a) := by
    intro a
    simp [p4_e, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
  simp only [h1, h2]
  rw [mul_left_comm]
  congr 1
  exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)

theorem p4_gauss_int (n : ℕ) (i i' : Fin n) :
    Integrable (fun z : Vec n => z i * z i') (gaussVec n) := by
  have hG : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance
  have hm : MemLp (id : Vec n → Vec n) ((2 : ℕ) : ℝ≥0∞) (gaussVec n) :=
    IsGaussian.memLp_id _ _ (by simp)
  have hi := hm.integrable_norm_pow (by norm_num)
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  simp only [id, Real.norm_eq_abs, abs_mul]
  have h1 : |z i| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z i
  have h2 : |z i'| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z i'
  rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

theorem p4_gauss_moment (n : ℕ) (i i' : Fin n) :
    ∫ z : Vec n, z i * z i' ∂(gaussVec n) = if i = i' then 1 else 0 := by
  have hm : MemLp (id : Vec n → Vec n) 2 (stdGaussian (Vec n)) :=
    IsGaussian.memLp_id _ _ (by simp)
  have h := covarianceBilin_apply hm (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single i' (1 : ℝ))
  rw [covarianceBilin_stdGaussian] at h
  simp only [id, integral_id_stdGaussian, sub_zero, EuclideanSpace.inner_single_left,
    map_one, one_mul] at h
  unfold gaussVec
  rw [← h, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp


noncomputable def p4_F {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r)) (k k' : p4_IC N T)
    (a : Fin r) (z : Vec (N a)) : ℝ :=
  if h : a ∈ T then 1 else z (k ⟨a, h⟩) * z (k' ⟨a, h⟩)

theorem p4_prodF {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r)) (k k' : p4_IC N T)
    (G : (a : Fin r) → Vec (N a)) :
    (∏ a : {a : Fin r // a ∉ T}, G a (k a)) * (∏ a : {a : Fin r // a ∉ T}, G a (k' a)) =
      ∏ a, p4_F T k k' a (G a) := by
  rw [← Finset.prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ T)]
  have h1 : ∀ a : {a : Fin r // a ∈ T}, p4_F T k k' a (G a) = 1 := by
    intro a; simp [p4_F, a.2]
  have h2 : ∀ a : {a : Fin r // a ∉ T}, p4_F T k k' a (G a) = G a (k a) * G a (k' a) := by
    intro a; simp [p4_F, a.2]
  simp only [h1, h2, Finset.prod_const_one, one_mul]

theorem p4_F_int {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r)) (k k' : p4_IC N T) (a : Fin r) :
    Integrable (p4_F T k k' a) (gaussVec (N a)) := by
  have : IsProbabilityMeasure (gaussVec (N a)) := by unfold gaussVec; infer_instance
  unfold p4_F
  by_cases h : a ∈ T
  · simp only [h, dif_pos]; exact integrable_const _
  · simp only [h, dif_neg, not_false_eq_true]; exact p4_gauss_int _ _ _

theorem p4_F_integral {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r)) (k k' : p4_IC N T)
    (a : Fin r) :
    ∫ z, p4_F T k k' a z ∂(gaussVec (N a)) =
      if h : a ∈ T then 1 else (if k ⟨a, h⟩ = k' ⟨a, h⟩ then 1 else 0) := by
  have : IsProbabilityMeasure (gaussVec (N a)) := by unfold gaussVec; infer_instance
  unfold p4_F
  by_cases h : a ∈ T
  · simp [h]
  · simp only [h, dif_neg, not_false_eq_true]; exact p4_gauss_moment _ _ _

theorem p4_prod_ite {r : ℕ} {N : Fin r → ℕ} (T : Finset (Fin r)) (k k' : p4_IC N T) :
    ∏ a : Fin r, (if h : a ∈ T then (1 : ℝ) else (if k ⟨a, h⟩ = k' ⟨a, h⟩ then 1 else 0)) =
      if k = k' then 1 else 0 := by
  by_cases hk : k = k'
  · subst hk
    simp only [if_true]
    exact Finset.prod_eq_one (fun a _ => by split_ifs <;> rfl)
  · rw [if_neg hk]
    obtain ⟨a, ha⟩ : ∃ a, k a ≠ k' a := by
      by_contra hc; push Not at hc; exact hk (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ (a : Fin r)) ?_
    rw [dif_neg a.2]
    simp [ha]

theorem p4_B_sq_int {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (j : p4_IT N T) :
    Integrable (fun G => p4_B A T G j ^ 2) (slotLaw N) ∧
      ∫ G, p4_B A T G j ^ 2 ∂(slotLaw N) = ∑ k : p4_IC N T, A ((p4_e N T).symm (j, k)) ^ 2 := by
  have : ∀ a, IsProbabilityMeasure (gaussVec (N a)) := fun a => by
    unfold gaussVec; infer_instance
  have hexp : ∀ G, p4_B A T G j ^ 2 = ∑ k : p4_IC N T, ∑ k' : p4_IC N T,
      A ((p4_e N T).symm (j, k)) * A ((p4_e N T).symm (j, k')) *
        ∏ a, p4_F T k k' a (G a) := by
    intro G
    unfold p4_B
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [← p4_prodF]; ring
  have hint : ∀ k k' : p4_IC N T, Integrable (fun G : (a : Fin r) → Vec (N a) =>
      A ((p4_e N T).symm (j, k)) * A ((p4_e N T).symm (j, k')) *
        ∏ a, p4_F T k k' a (G a)) (slotLaw N) := by
    intro k k'
    exact (Integrable.fintype_prod_dep (fun a => p4_F_int T k k' a)).const_mul _
  simp_rw [hexp]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k', ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ => hint k k']
  have : ∀ k' : p4_IC N T, ∫ G : (a : Fin r) → Vec (N a),
      A ((p4_e N T).symm (j, k)) * A ((p4_e N T).symm (j, k')) *
        ∏ a, p4_F T k k' a (G a) ∂(slotLaw N) =
      A ((p4_e N T).symm (j, k)) * A ((p4_e N T).symm (j, k')) * (if k = k' then 1 else 0) := by
    intro k'
    rw [integral_const_mul]
    congr 1
    unfold slotLaw
    rw [integral_fintype_prod_eq_prod]
    simp_rw [p4_F_integral]
    exact p4_prod_ite T k k'
  simp_rw [this]
  simp [sq]

theorem p4_sq_le {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) :
    partialSup A T G ^ 2 ≤ ∑ j : p4_IT N T, p4_B A T G j ^ 2 := by
  have hS : 0 ≤ ∑ j : p4_IT N T, p4_B A T G j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : partialSup A T G ≤ √(∑ j : p4_IT N T, p4_B A T G j ^ 2) := by
    refine p4_partialSup_le A T G _ (fun x hx => ?_)
    rw [p4_eval_split]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : p4_IT N T => ∏ a : {a : Fin r // a ∈ T}, x a (j a)) (fun j => p4_B A T G j)
    have h2 : ∑ j : p4_IT N T, (∏ a : {a : Fin r // a ∈ T}, x a (j a)) ^ 2 =
        ∏ a : {a : Fin r // a ∈ T}, ‖x a‖ ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq, Fintype.prod_sum, ← Finset.prod_pow]
    have h3 : ∏ a : {a : Fin r // a ∈ T}, ‖x a‖ ^ 2 ≤ 1 :=
      Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun a _ => by
        have := hx a a.2
        nlinarith [norm_nonneg (x a)])
    rw [h2] at h1
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (h1.trans ?_)
    calc (∏ a : {a : Fin r // a ∈ T}, ‖x a‖ ^ 2) * ∑ j : p4_IT N T, p4_B A T G j ^ 2
        ≤ 1 * ∑ j : p4_IT N T, p4_B A T G j ^ 2 := mul_le_mul_of_nonneg_right h3 hS
      _ = _ := one_mul _
  have h0 : 0 ≤ partialSup A T G := (abs_nonneg _).trans
    (p4_le_partialSup A T G 0 (fun a _ => by simp))
  calc partialSup A T G ^ 2 ≤ (√(∑ j : p4_IT N T, p4_B A T G j ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = _ := Real.sq_sqrt hS

theorem partialSup_sq_integral_le {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N)
    (T : Finset (Fin r)) :
    ∫ G, partialSup A T G ^ 2 ∂(slotLaw N) ≤ hsNorm A ^ 2 := by
  have hint : Integrable (fun G => ∑ j : p4_IT N T, p4_B A T G j ^ 2) (slotLaw N) :=
    integrable_finsetSum _ fun j _ => (p4_B_sq_int A T j).1
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun G => sq_nonneg _) hint
    (Filter.Eventually.of_forall fun G => p4_sq_le A T G)).trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun j _ => (p4_B_sq_int A T j).1]
  simp_rw [fun j => (p4_B_sq_int A T j).2]
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← Equiv.sum_comp (p4_e N T).symm, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]


/-! ## P5: final assembly -/

lemma p5_rpow_le_one_add_pow {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) {m : ℕ} (hm : s ≤ m) :
    a ^ s ≤ 1 + a ^ m := by
  rcases le_or_gt a 1 with h | h
  · have := Real.rpow_le_one ha h hs
    have : 0 ≤ a ^ m := pow_nonneg ha m
    linarith
  · have : a ^ s ≤ a ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hm
    rw [Real.rpow_natCast] at this; linarith

lemma p5_continuous_of_polyLip {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C : ℝ}
    {k : ℕ} (hf : PolyLip f C k) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun y => C * (1 + ‖y‖ + ‖x‖) ^ k * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have : Continuous (fun y => C * (1 + ‖y‖ + ‖x‖) ^ k * ‖y - x‖) := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hg
  rw [Real.norm_eq_abs]; exact hf y x

lemma p5_int_rpow {r : ℕ} {N : Fin r → ℕ} {h : ((a : Fin r) → Vec (N a)) → ℝ}
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (C : ℝ) (k : ℕ)
    (hb : ∀ x, h x ≤ C * (1 + ‖x‖) ^ k) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x => h x ^ s) (slotLaw N) := by
  set m := ⌈s⌉₊
  have hint : Integrable (fun x => 1 + |C| ^ m * (1 + ‖x‖) ^ (k * m)) (slotLaw N) :=
    (integrable_const 1).add ((integrable_poly_slot N (k * m)).const_mul _)
  refine hint.mono' (hm.pow_const s).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 x) s)]
  refine (p5_rpow_le_one_add_pow (h0 x) hs (Nat.le_ceil s)).trans ?_
  have h1 : h x ≤ |C| * (1 + ‖x‖) ^ k := (hb x).trans (by gcongr; exact le_abs_self C)
  calc 1 + h x ^ m ≤ 1 + (|C| * (1 + ‖x‖) ^ k) ^ m := by gcongr; exact h0 x
    _ = 1 + |C| ^ m * (1 + ‖x‖) ^ (k * m) := by rw [mul_pow, ← pow_mul]

lemma p5_eLpNorm_toReal {α : Type*} [MeasurableSpace α] (μ : Measure α) {h : α → ℝ}
    (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x) {s : ℝ} (hs : 0 < s) :
    (eLpNorm h (ENNReal.ofReal s) μ).toReal = (∫ x, h x ^ s ∂μ) ^ (1 / s) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs) (by simp),
    ENNReal.toReal_ofReal hs.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Real.rpow_nonneg (h0 x) s)
      (hm.aemeasurable.pow_const s).aestronglyMeasurable]
  congr 2
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_of_nonneg (h0 x), ENNReal.ofReal_rpow_of_nonneg (h0 x) hs.le]

lemma p5_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x) {p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun x => h x ^ p) μ) : MemLp h (ENNReal.ofReal p) μ := by
  refine (integrable_norm_rpow_iff hm (by simpa using hp) (by simp)).1 ?_
  convert hi using 2 with x
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (h0 x)]

/-- `|a^p - b^p| ≤ p max(a,b)^{p-1} |a - b|` for `p ≥ 1`. -/
lemma p5_rpow_sub_le_aux {a b p : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hp : 1 ≤ p) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  rcases eq_or_lt_of_le (hb.trans hab) with ha | ha
  · have : b = 0 := le_antisymm (ha ▸ hab) hb
    subst this; rw [← ha]; simp
  have ht : -1 ≤ b / a - 1 := by have := div_nonneg hb ha.le; linarith
  have hB := one_add_mul_self_le_rpow_one_add ht hp
  rw [add_sub_cancel, Real.div_rpow hb ha.le] at hB
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h1 : a ^ (p - 1) = a ^ p / a := Real.rpow_sub_one ha.ne' p
  rw [le_div_iff₀ hap] at hB
  rw [h1]
  have : a ^ p / a * (a - b) = a ^ p * (1 - b / a) := by field_simp
  rw [mul_assoc, this]
  nlinarith

lemma p5_rpow_sub_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    |a ^ p - b ^ p| ≤ p * (max a b) ^ (p - 1) * |a - b| := by
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h (by linarith))),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact p5_rpow_sub_le_aux hb h hp
  · rw [max_eq_right h, abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha h (by linarith))),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact p5_rpow_sub_le_aux ha h hp

lemma p5_hasDerivAt_M {r : ℕ} {N : Fin r → ℕ} {h : ((a : Fin r) → Vec (N a)) → ℝ}
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (C : ℝ) (k : ℕ)
    (hb : ∀ x, h x ≤ C * (1 + ‖x‖) ^ k) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s => ∫ x, h x ^ s ∂(slotLaw N))
      (∫ x, h x ^ s₀ * Real.log (h x) ∂(slotLaw N)) s₀ := by
  have hball : Metric.ball s₀ (s₀ / 2) ∈ 𝓝 s₀ := Metric.ball_mem_nhds _ (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := slotLaw N)
    (F := fun s x => h x ^ s) (F' := fun s x => h x ^ s * Real.log (h x))
    (bound := fun x => 2 / s₀ + h x ^ (2 * s₀ + 1)) hball
    (Eventually.of_forall fun s => (hm.pow_const s).aestronglyMeasurable)
    (p5_int_rpow hm h0 C k hb s₀ hs₀.le)
    ((hm.pow_const s₀).mul (Real.measurable_log.comp hm)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_)
    ((integrable_const _).add (p5_int_rpow hm h0 C k hb _ (by linarith)))
    (Eventually.of_forall fun x s hs => ?_)
  · exact key.2
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs1 : s₀ / 2 < s := by linarith
    have hs2 : s < 2 * s₀ := by linarith
    rw [Real.norm_eq_abs]
    have hpos : 0 ≤ h x ^ (2 * s₀ + 1) := Real.rpow_nonneg (h0 x) _
    have h2s : 0 < 2 / s₀ := by positivity
    rcases eq_or_lt_of_le (h0 x) with hx | hx
    · have : |h x ^ s * Real.log (h x)| = 0 := by rw [← hx]; simp
      linarith
    rcases le_or_gt (h x) 1 with h1 | h1
    · have H := Real.abs_log_mul_self_rpow_lt (h x) (s₀ / 2) hx h1 (by linarith)
      have hle : h x ^ s ≤ h x ^ (s₀ / 2) := Real.rpow_le_rpow_of_exponent_ge hx h1 hs1.le
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (h0 x) _), one_div_div] at H
      have : h x ^ s * |Real.log (h x)| ≤ h x ^ (s₀ / 2) * |Real.log (h x)| := by gcongr
      nlinarith [abs_nonneg (Real.log (h x))]
    · have hlog0 : 0 ≤ Real.log (h x) := Real.log_nonneg h1.le
      have hlog : Real.log (h x) ≤ h x := Real.log_le_self (h0 x)
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (h0 x) _) hlog0)]
      have hle : h x ^ s ≤ h x ^ (2 * s₀) := Real.rpow_le_rpow_of_exponent_le h1.le hs2.le
      have e : h x ^ (2 * s₀ + 1) = h x ^ (2 * s₀) * h x := by
        rw [Real.rpow_add hx, Real.rpow_one]
      rw [e]
      have : h x ^ s * Real.log (h x) ≤ h x ^ (2 * s₀) * h x :=
        mul_le_mul hle hlog hlog0 (Real.rpow_nonneg (h0 x) _)
      linarith
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs1 : 0 < s := by linarith
    rcases eq_or_lt_of_le (h0 x) with hx | hx
    · simp only [← hx, Real.log_zero, mul_zero]
      have : (fun s : ℝ => (0 : ℝ) ^ s) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hs1] with t ht
        exact Real.zero_rpow ht.ne'
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq this
    · exact (Real.hasStrictDerivAt_const_rpow hx s).hasDerivAt

lemma p5_polyLip_rpow {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    {C Cb : ℝ} (hC : 0 ≤ C) (hCb : 0 ≤ Cb) {k : ℕ} (hf : PolyLip f C k)
    (hb : ∀ x, f x ≤ Cb * (1 + ‖x‖) ^ k) {p : ℝ} (hp : 1 ≤ p) :
    PolyLip (fun x => f x ^ p) (p * (1 + Cb ^ ⌈p - 1⌉₊) * C) (k * ⌈p - 1⌉₊ + k) := by
  intro x y
  set m := ⌈p - 1⌉₊
  set R := 1 + ‖x‖ + ‖y‖
  have hR1 : 1 ≤ R := by have := norm_nonneg x; have := norm_nonneg y; linarith
  have hRx : (1 + ‖x‖) ^ k ≤ R ^ k := by gcongr; linarith [norm_nonneg y]
  have hRy : (1 + ‖y‖) ^ k ≤ R ^ k := by gcongr; linarith [norm_nonneg x]
  have hmax0 : 0 ≤ max (f x) (f y) := le_max_of_le_left (hf0 x)
  have hmax : max (f x) (f y) ≤ Cb * R ^ k :=
    max_le ((hb x).trans (by gcongr)) ((hb y).trans (by gcongr))
  have h1 : max (f x) (f y) ^ (p - 1) ≤ (1 + Cb ^ m) * R ^ (k * m) := by
    refine (p5_rpow_le_one_add_pow hmax0 (by linarith) (Nat.le_ceil _)).trans ?_
    have hRk : 1 ≤ R ^ (k * m) := one_le_pow₀ hR1
    have : max (f x) (f y) ^ m ≤ Cb ^ m * R ^ (k * m) := by
      calc max (f x) (f y) ^ m ≤ (Cb * R ^ k) ^ m := pow_le_pow_left₀ hmax0 hmax m
        _ = Cb ^ m * R ^ (k * m) := by rw [mul_pow, ← pow_mul]
    nlinarith [pow_nonneg hCb m]
  calc |f x ^ p - f y ^ p| ≤ p * (max (f x) (f y)) ^ (p - 1) * |f x - f y| :=
        p5_rpow_sub_le (hf0 x) (hf0 y) hp
    _ ≤ p * ((1 + Cb ^ m) * R ^ (k * m)) * (C * R ^ k * ‖x - y‖) := by
        gcongr
        exact hf x y
    _ = p * (1 + Cb ^ m) * C * R ^ (k * m + k) * ‖x - y‖ := by rw [pow_add]; ring

lemma p5_slope_rpow {r : ℕ} {N : Fin r → ℕ} (f ℓ : ((a : Fin r) → Vec (N a)) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfc : Continuous f) (hℓ0 : ∀ x, 0 ≤ ℓ x) {p : ℝ} (hp : 1 ≤ p)
    (hs : ∀ x v, ∀ η > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |f (x + t • v) - f x| ≤ (ℓ x * √(∑ a, ‖v a‖ ^ 2) + η) * |t|) :
    ∀ x v, ∀ η > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |f (x + t • v) ^ p - f x ^ p| ≤
        (p * f x ^ (p - 1) * ℓ x * √(∑ a, ‖v a‖ ^ 2) + η) * |t| := by
  intro x v η hη
  set w := √(∑ a, ‖v a‖ ^ 2)
  set L := ℓ x * w with hL
  set P := p * f x ^ (p - 1) with hP
  have hL0 : 0 ≤ L := mul_nonneg (hℓ0 x) (Real.sqrt_nonneg _)
  have hP0 : 0 ≤ P := mul_nonneg (by linarith) (Real.rpow_nonneg (hf0 x) _)
  set η' := η / (3 * (P + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  set δ := η / (3 * (L + η' + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set F : ℝ → ℝ := fun t => p * (max (f (x + t • v)) (f x)) ^ (p - 1) with hF
  have hFc : Continuous F := by
    refine continuous_const.mul (Continuous.rpow_const ?_ (fun _ => Or.inr (by linarith)))
    exact (hfc.comp (continuous_const.add (continuous_id.smul continuous_const))).max
      continuous_const
  have hF0 : F 0 = P := by simp [hF, hP]
  have hFev : ∀ᶠ t in 𝓝 (0 : ℝ), F t < P + δ := by
    have := hFc.tendsto 0
    rw [hF0] at this
    exact this.eventually (gt_mem_nhds (by linarith : P < P + δ))
  filter_upwards [hs x v η' hη'0, hFev] with t h1 h2
  have hFt0 : 0 ≤ F t :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_of_le_right (hf0 x)) _)
  have e1 : P * η' ≤ η / 3 := by
    have : P * η' = η / 3 * (P / (P + 1)) := by rw [hη']; field_simp
    rw [this]
    have : P / (P + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have e2 : δ * (L + η') ≤ η / 3 := by
    have : δ * (L + η') = η / 3 * ((L + η') / (L + η' + 1)) := by rw [hδ]; field_simp
    rw [this]
    have : (L + η') / (L + η' + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have ht0 : 0 ≤ |t| := abs_nonneg t
  calc |f (x + t • v) ^ p - f x ^ p|
      ≤ F t * |f (x + t • v) - f x| := p5_rpow_sub_le (hf0 _) (hf0 x) hp
    _ ≤ F t * ((L + η') * |t|) := mul_le_mul_of_nonneg_left h1 hFt0
    _ ≤ (P + δ) * ((L + η') * |t|) :=
        mul_le_mul_of_nonneg_right h2.le (mul_nonneg (by linarith) ht0)
    _ = (P * L + P * η' + δ * (L + η')) * |t| := by ring
    _ ≤ (P * L + η) * |t| := mul_le_mul_of_nonneg_right (by linarith) ht0
    _ = (p * f x ^ (p - 1) * ℓ x * w + η) * |t| := by rw [hP, hL]; ring

lemma p5_polyLip_mono {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {C C' : ℝ} {k k' : ℕ}
    (hf : PolyLip f C k) (hC : 0 ≤ C) (hCC' : C ≤ C') (hk : k ≤ k') : PolyLip f C' k' := by
  intro x y
  have hR1 : 1 ≤ 1 + ‖x‖ + ‖y‖ := by have := norm_nonneg x; have := norm_nonneg y; linarith
  calc |f x - f y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := hf x y
    _ ≤ C' * (1 + ‖x‖ + ‖y‖) ^ k' * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCC' (pow_le_pow_right₀ hR1 hk) (by positivity)
          (hC.trans hCC')) (norm_nonneg _)

lemma p5_phi_cont {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) :
    Continuous (partialSup A T) := by
  obtain ⟨C, hC⟩ := partialSup_polyLip A T
  exact p5_continuous_of_polyLip hC

lemma p5_mg {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) {s : ℝ}
    (hs : 0 < s) :
    momentGrowth A T s = (∫ G, partialSup A T G ^ s ∂(slotLaw N)) ^ (2 / s) := by
  unfold momentGrowth
  rw [p5_eLpNorm_toReal _ (p5_phi_cont A T).aestronglyMeasurable (partialSup_nonneg A T) hs,
    ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun G => Real.rpow_nonneg (partialSup_nonneg A T G) s)]
  congr 1; push_cast; ring

lemma p5_main {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) (s : ℝ)
    (hs : 2 ≤ s) : ∃ D : ℝ, HasDerivAt (momentGrowth A T) D s ∧
      D ≤ ∑ b ∈ Finset.univ \ T, momentGrowth A (insert b T) s := by
  have hs0 : 0 < s := by linarith
  set γ := slotLaw N with hγ
  set φ := partialSup A T with hφ
  have hφc : Continuous φ := p5_phi_cont A T
  have hφm : Measurable φ := hφc.measurable
  have hφ0 : ∀ x, 0 ≤ φ x := partialSup_nonneg A T
  obtain ⟨Cb, hCb⟩ := partialSup_bound A T
  set M := ∫ x, φ x ^ s ∂γ with hMdef
  have hM0 : 0 ≤ M := integral_nonneg fun x => Real.rpow_nonneg (hφ0 x) s
  have hmg : momentGrowth A T =ᶠ[𝓝 s] fun t => (∫ x, φ x ^ t ∂γ) ^ (2 / t) := by
    filter_upwards [lt_mem_nhds hs0] with t ht
    exact p5_mg A T ht
  have hsum_nonneg : 0 ≤ ∑ b ∈ Finset.univ \ T, momentGrowth A (insert b T) s :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hM0 with hM | hM
  · refine ⟨0, ?_, hsum_nonneg⟩
    have hae0 : (fun x => φ x ^ s) =ᵐ[γ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hφ0 x) s)
        (p5_int_rpow hφm hφ0 Cb r hCb s hs0.le)).1 hM.symm
    have hae : ∀ᵐ x ∂γ, φ x = 0 := by
      filter_upwards [hae0] with x hx
      exact (Real.rpow_eq_zero (hφ0 x) hs0.ne').1 hx
    have hz : (fun t => (∫ x, φ x ^ t ∂γ) ^ (2 / t)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hs0] with t ht
      have : ∫ x, φ x ^ t ∂γ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        simp [hx, Real.zero_rpow ht.ne']
      rw [this, Real.zero_rpow (by positivity)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (hmg.trans hz)
  -- main case `M > 0`
  have hdM := p5_hasDerivAt_M hφm hφ0 Cb r hCb hs0
  have hg : HasDerivAt (fun t : ℝ => 2 / t) (-2 / s ^ 2) s := by
    have h := (hasDerivAt_inv hs0.ne').const_mul (2 : ℝ)
    have e : (fun t : ℝ => 2 / t) = fun t => 2 * t⁻¹ := funext fun t => div_eq_mul_inv _ _
    rw [e]
    exact h.congr_deriv (by ring)
  have hH := hdM.rpow hg hM
  refine ⟨_, hH.congr_of_eventuallyEq hmg, ?_⟩
  beta_reduce
  set M' := ∫ x, φ x ^ s * Real.log (φ x) ∂γ with hM'def
  -- notation for the remaining pieces
  set S := Finset.univ \ T with hS
  set Lsq : ((a : Fin r) → Vec (N a)) → ℝ :=
    fun x => ∑ b ∈ S, partialSup A (insert b T) x ^ 2 with hLsq
  set ℓ : ((a : Fin r) → Vec (N a)) → ℝ := fun x => √(Lsq x) with hℓ
  set p := s / 2 with hp
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hLsq0 : ∀ x, 0 ≤ Lsq x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLsqc : Continuous Lsq := by
    rw [hLsq]
    exact continuous_finsetSum _ fun b _ => (p5_phi_cont A (insert b T)).pow 2
  have hℓc : Continuous ℓ := hLsqc.sqrt
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x => Real.sqrt_nonneg _
  -- constants
  choose Cf hCf using fun b : Fin r => partialSup_bound A (insert b T)
  set CL2 := ∑ b ∈ S, (max (Cf b) 0) ^ 2 with hCL2
  have hCL20 : 0 ≤ CL2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLsqb : ∀ x, Lsq x ≤ CL2 * (1 + ‖x‖) ^ (2 * r) := by
    intro x
    rw [hCL2, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : partialSup A (insert b T) x ≤ max (Cf b) 0 * (1 + ‖x‖) ^ r :=
      (hCf b x).trans (by gcongr; exact le_max_left _ _)
    calc partialSup A (insert b T) x ^ 2 ≤ (max (Cf b) 0 * (1 + ‖x‖) ^ r) ^ 2 :=
          pow_le_pow_left₀ (partialSup_nonneg A _ x) h1 2
      _ = max (Cf b) 0 ^ 2 * (1 + ‖x‖) ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  obtain ⟨CL, hCL⟩ := partialSup_polyLip A T
  set CL' := max CL 0
  have hCL' : PolyLip φ CL' r := by
      intro x y
      have hR : 0 ≤ (1 + ‖x‖ + ‖y‖) ^ r * ‖x - y‖ := by positivity
      calc |φ x - φ y| ≤ CL * (1 + ‖x‖ + ‖y‖) ^ r * ‖x - y‖ := hCL x y
        _ ≤ CL' * (1 + ‖x‖ + ‖y‖) ^ r * ‖x - y‖ := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR
  change M' * (2 / s) * M ^ (2 / s - 1) + -2 / s ^ 2 * M ^ (2 / s) * Real.log M ≤ _
  -- the LSI applied to `φ^{s/2}`
  set m := ⌈p - 1⌉₊ with hm
  set Cb' := max Cb 0 with hCb'def
  have hCb'0 : 0 ≤ Cb' := le_max_right _ _
  have hCb' : ∀ x, φ x ≤ Cb' * (1 + ‖x‖) ^ r :=
    fun x => (hCb x).trans (by gcongr; exact le_max_left _ _)
  have hgLip : PolyLip (fun x => φ x ^ p) (p * (1 + Cb' ^ m) * CL') (r * m + r) :=
    p5_polyLip_rpow φ hφ0 (le_max_right _ _) hCb'0 hCL' hCb' hp1
  set ℓg : ((a : Fin r) → Vec (N a)) → ℝ := fun x => p * φ x ^ (p - 1) * ℓ x with hℓg
  set C2 := p * (1 + Cb' ^ m) * (1 + CL2) with hC2
  have hℓgb : ∀ x, ℓg x ≤ C2 * (1 + ‖x‖) ^ (r * m + 2 * r) := by
    intro x
    have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h1 : φ x ^ (p - 1) ≤ (1 + Cb' ^ m) * (1 + ‖x‖) ^ (r * m) := by
      refine (p5_rpow_le_one_add_pow (hφ0 x) (by linarith) (Nat.le_ceil _)).trans ?_
      have hRk : 1 ≤ (1 + ‖x‖) ^ (r * m) := one_le_pow₀ hx1
      have : φ x ^ m ≤ Cb' ^ m * (1 + ‖x‖) ^ (r * m) := by
        calc φ x ^ m ≤ (Cb' * (1 + ‖x‖) ^ r) ^ m := pow_le_pow_left₀ (hφ0 x) (hCb' x) m
          _ = Cb' ^ m * (1 + ‖x‖) ^ (r * m) := by rw [mul_pow, ← pow_mul]
      nlinarith [pow_nonneg hCb'0 m]
    have h2 : ℓ x ≤ (1 + CL2) * (1 + ‖x‖) ^ (2 * r) := by
      have hsq : ℓ x ≤ 1 + Lsq x := by
        show √(Lsq x) ≤ 1 + Lsq x
        rw [show (1 + Lsq x) = √((1 + Lsq x) ^ 2) from
          (Real.sqrt_sq (by linarith [hLsq0 x])).symm]
        exact Real.sqrt_le_sqrt (by nlinarith [hLsq0 x])
      have hP1 : 1 ≤ (1 + ‖x‖) ^ (2 * r) := one_le_pow₀ hx1
      have := hLsqb x
      nlinarith
    have hp0 : 0 ≤ p := by linarith
    calc ℓg x = p * φ x ^ (p - 1) * ℓ x := rfl
      _ ≤ p * ((1 + Cb' ^ m) * (1 + ‖x‖) ^ (r * m)) * ((1 + CL2) * (1 + ‖x‖) ^ (2 * r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hp0) h2 (hℓ0 x)
            (mul_nonneg hp0 (by positivity))
      _ = C2 * (1 + ‖x‖) ^ (r * m + 2 * r) := by rw [hC2, pow_add]; ring
  set Cc := max (p * (1 + Cb' ^ m) * CL') C2 with hCc
  have hgLip' : PolyLip (fun x => φ x ^ p) Cc (r * m + 2 * r) :=
    p5_polyLip_mono hgLip (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (le_max_right _ _)) (le_max_left _ _) (by omega)
  have hℓgb' : ∀ x, ℓg x ≤ Cc * (1 + ‖x‖) ^ (r * m + 2 * r) := fun x =>
    (hℓgb x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hℓgm : Measurable ℓg :=
    ((continuous_const.mul (hφc.rpow_const fun _ => Or.inr (by linarith))).mul hℓc).measurable
  have hℓg0 : ∀ x, 0 ≤ ℓg x := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hφ0 x) _)) (hℓ0 x)
  have hslope_g := p5_slope_rpow φ ℓ hφ0 hφc hℓ0 hp1
    (fun x v η hη => partialSup_slope A T x v η hη)
  have hLSI := lsi_slot (fun x => φ x ^ p) ℓg Cc (r * m + 2 * r) hgLip' hℓgm hℓg0 hℓgb' hslope_g
  have hgsq : (fun x => (fun x => φ x ^ p) x ^ 2) = fun x => φ x ^ s := by
    funext x
    show (φ x ^ p) ^ 2 = φ x ^ s
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hφ0 x)]
    congr 1; rw [hp]; push_cast; ring
  rw [hgsq] at hLSI
  have hent : ent γ (fun x => φ x ^ s) = s * M' - M * Real.log M := by
    unfold ent
    congr 1
    rw [hM'def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show φ x ^ s * Real.log (φ x ^ s) = s * (φ x ^ s * Real.log (φ x))
    rcases eq_or_lt_of_le (hφ0 x) with hx | hx
    · rw [← hx, Real.zero_rpow hs0.ne']; simp
    · rw [Real.log_rpow hx]; ring
  rw [hent] at hLSI
  set J := ∫ x, φ x ^ (s - 2) * Lsq x ∂γ with hJdef
  have hfish : 2 * ∫ x, ℓg x ^ 2 ∂γ = s ^ 2 / 2 * J := by
    have e : ∀ x, ℓg x ^ 2 = s ^ 2 / 4 * (φ x ^ (s - 2) * Lsq x) := by
      intro x
      show (p * φ x ^ (p - 1) * √(Lsq x)) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt (hLsq0 x), ← Real.rpow_natCast (φ x ^ (p - 1)),
        ← Real.rpow_mul (hφ0 x)]
      have e2 : (p - 1) * ((2 : ℕ) : ℝ) = s - 2 := by rw [hp]; push_cast; ring
      rw [e2, hp]; ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, hJdef]; ring
  rw [hfish] at hLSI
  -- Hölder
  set K := (∫ x, Lsq x ^ (s / 2) ∂γ) ^ (2 / s) with hKdef
  have hintL : Integrable (fun x => Lsq x ^ (s / 2)) γ :=
    p5_int_rpow hLsqc.measurable hLsq0 CL2 (2 * r) hLsqb (s / 2) (by positivity)
  have hJ : J ≤ M ^ ((s - 2) / s) * K := by
    rcases eq_or_lt_of_le hs with h2 | h2
    · have e0 : s - 2 = 0 := by linarith
      have e1 : s / 2 = 1 := by rw [← h2]; norm_num
      have e2 : 2 / s = 1 := by rw [← h2]; norm_num
      rw [hJdef, hKdef, e0, e1, e2]
      simp [Real.rpow_zero, Real.rpow_one]
    · have hP : (s / (s - 2)).HolderConjugate (s / 2) := by
        refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
        · rw [lt_div_iff₀ (by linarith)]; linarith
        · rw [inv_div, inv_div]; field_simp; ring
      have e1 : ∀ x, (φ x ^ (s - 2)) ^ (s / (s - 2)) = φ x ^ s := fun x => by
        rw [← Real.rpow_mul (hφ0 x)]; congr 1; field_simp
      have hmemf : MemLp (fun x => φ x ^ (s - 2)) (ENNReal.ofReal (s / (s - 2))) γ := by
        refine p5_memLp (hφm.pow_const _).aestronglyMeasurable
          (fun x => Real.rpow_nonneg (hφ0 x) _) (by apply div_pos <;> linarith) ?_
        simp_rw [e1]
        exact p5_int_rpow hφm hφ0 Cb r hCb s hs0.le
      have hmemg : MemLp Lsq (ENNReal.ofReal (s / 2)) γ :=
        p5_memLp hLsqc.aestronglyMeasurable hLsq0 (by positivity) hintL
      have H := integral_mul_le_Lp_mul_Lq_of_nonneg hP
        (Eventually.of_forall fun x => Real.rpow_nonneg (hφ0 x) _)
        (Eventually.of_forall hLsq0) hmemf hmemg
      simp_rw [e1] at H
      rw [one_div_div, one_div_div] at H
      exact H
  -- Minkowski
  have hφbsq : ∀ b x, partialSup A (insert b T) x ^ 2 ≤
      max (Cf b) 0 ^ 2 * (1 + ‖x‖) ^ (2 * r) := by
    intro b x
    have h1 : partialSup A (insert b T) x ≤ max (Cf b) 0 * (1 + ‖x‖) ^ r :=
      (hCf b x).trans (by gcongr; exact le_max_left _ _)
    calc partialSup A (insert b T) x ^ 2 ≤ (max (Cf b) 0 * (1 + ‖x‖) ^ r) ^ 2 :=
          pow_le_pow_left₀ (partialSup_nonneg A _ x) h1 2
      _ = max (Cf b) 0 ^ 2 * (1 + ‖x‖) ^ (2 * r) := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  have hK : K ≤ ∑ b ∈ S, momentGrowth A (insert b T) s := by
    have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (s / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmeasb : ∀ b ∈ S, AEStronglyMeasurable
        (fun x => partialSup A (insert b T) x ^ 2) γ :=
      fun b _ => ((p5_phi_cont A _).pow 2).aestronglyMeasurable
    have hmink := eLpNorm_sum_le hmeasb hq
    have hsumfun : (∑ b ∈ S, fun x => partialSup A (insert b T) x ^ 2) = Lsq := by
      funext x; simp [hLsq, Finset.sum_apply]
    rw [hsumfun] at hmink
    have hfin : ∀ b ∈ S, eLpNorm (fun x => partialSup A (insert b T) x ^ 2)
        (ENNReal.ofReal (s / 2)) γ ≠ ⊤ := fun b _ =>
      (p5_memLp ((p5_phi_cont A _).pow 2).aestronglyMeasurable (fun x => sq_nonneg _)
        (by positivity) (p5_int_rpow ((p5_phi_cont A _).pow 2).measurable
          (fun x => sq_nonneg _) _ (2 * r) (hφbsq b) (s / 2) (by positivity))).eLpNorm_ne_top
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hmink
    rw [ENNReal.toReal_sum hfin,
      p5_eLpNorm_toReal γ hLsqc.aestronglyMeasurable hLsq0 (by positivity)] at h1
    calc K = (∫ x, Lsq x ^ (s / 2) ∂γ) ^ (1 / (s / 2)) := by rw [hKdef, one_div_div]
      _ ≤ _ := h1
      _ = ∑ b ∈ S, momentGrowth A (insert b T) s := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [p5_eLpNorm_toReal (h := fun x => partialSup A (insert b T) x ^ 2) γ
          ((p5_phi_cont A _).pow 2).aestronglyMeasurable
          (fun x => sq_nonneg _) (by positivity), p5_mg A _ hs0, one_div_div]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show (partialSup A (insert b T) x ^ 2) ^ (s / 2) = partialSup A (insert b T) x ^ s
        rw [← Real.rpow_natCast, ← Real.rpow_mul (partialSup_nonneg A _ x)]
        congr 1; push_cast; ring
  -- combine
  set E := M ^ (2 / s - 1) with hEdef
  have hE0 : 0 ≤ E := Real.rpow_nonneg hM0 _
  have hE : M ^ (2 / s) = E * M := by rw [hEdef, Real.rpow_sub_one hM.ne']; field_simp
  have hEM : E * M ^ ((s - 2) / s) = 1 := by
    rw [hEdef, ← Real.rpow_add hM]
    have : 2 / s - 1 + (s - 2) / s = 0 := by field_simp; ring
    rw [this, Real.rpow_zero]
  calc M' * (2 / s) * E + -2 / s ^ 2 * M ^ (2 / s) * Real.log M
      = 2 / s ^ 2 * E * (s * M' - M * Real.log M) := by rw [hE]; field_simp; ring
    _ ≤ 2 / s ^ 2 * E * (s ^ 2 / 2 * J) :=
        mul_le_mul_of_nonneg_left hLSI (mul_nonneg (by positivity) hE0)
    _ = E * J := by field_simp
    _ ≤ E * (M ^ ((s - 2) / s) * K) := mul_le_mul_of_nonneg_left hJ hE0
    _ = K := by rw [← mul_assoc, hEM, one_mul]
    _ ≤ _ := hK

end VSPSqrt.L61Aux

open VSPSqrt VSPSqrt.L61Aux in
theorem solution {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r)) :
    momentGrowth A T 2 ≤ hsNorm A ^ 2 ∧
      ∀ s : ℝ, 2 ≤ s → ∃ D : ℝ, HasDerivAt (momentGrowth A T) D s ∧
        D ≤ ∑ b ∈ Finset.univ \ T, momentGrowth A (insert b T) s := by
  refine ⟨?_, fun s hs => p5_main A T s hs⟩
  rw [p5_mg A T two_pos]
  have e : ∀ G, partialSup A T G ^ (2 : ℝ) = partialSup A T G ^ 2 := fun G => by
    rw [← Real.rpow_natCast]; norm_num
  simp_rw [e]
  norm_num
  exact partialSup_sq_integral_le A T
