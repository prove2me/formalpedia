-- Prove2me | Definitions.hex_0a.hex_44.Def_EthierKurtz_gp_support_B
-- name    : EthierKurtz_gp_support_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:35:44.591061+00:00
-- url     : https://prove2.me/theorems/0a440272-018b-5a8a-bf89-db4e11c28dc1
-- title:
--   Gaussian potentials II: Gaussian densities, integration by parts, heat kernels
-- statement:
--   Support library (part 2 of 4) for the Gaussian potential estimates of Stroock–Varadhan, Chapter 7, §7.1.
--
--   It contains: the isotropic Gaussian density $g_v(u)=(2\pi v)^{-d/2}e^{-|u|^2/(2v)}$ and its derivatives $g^{(1)}_v=-\partial_e g_v$, $g^{(2)}_v=\partial_e\partial_{e'}g_v$ with their moment bounds; integration by parts against $g_v$; the weighted Jensen inequality
--   $$\Big(\int ab\,d\mu\Big)^p\le\Big(\int a\,d\mu\Big)^{p-1}\int ab^p\,d\mu ;$$
--   the $L^p$ bounds $\|P_{B+v}\partial_e\psi\|_{L^p}\le \frac{m_1}{\sqrt v}\|\psi\|_{L^p}$ and $\sup|P_{B+v}\psi|\le \|g_v\|_{L^{p'}}\|\psi\|_{L^p}$; and the second-derivative heat kernel $k(t,s,u)=P_{A(t,s)-v}g^{(2)}_{v}(u)$, $v=c(s-t)/2$, with its $L^1$, moment, shift and semigroup estimates and the representation $\int k(t,s,u)\varphi(x+u)\,du=P_{A(t,s)}(\partial_e\partial_{e'}\varphi)(x)$. Sorry-free.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the operator G_λ for coefficients a(t) independent of x and its L^p estimates; Calderón–Zygmund estimates of the Appendix); Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces (AMS GSM 96, 2008), Ch. 4.

import Definitions.hex_05.hex_6d.Def_EthierKurtz_gp_support_A
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def gv (d : ℕ) (v : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * v))
lemma gv_pos {v : ℝ} (hv : 0 < v) (u : E) : 0 < gv d v u := by
  unfold gv; have : 0 < 2 * Real.pi * v := by positivity
  positivity
lemma gv_cont (v : ℝ) : Continuous (gv d v) := by unfold gv; fun_prop
lemma integrable_gv {v : ℝ} (hv : 0 < v) : Integrable (gv d v) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := ((1 / (2 * v) : ℝ) : ℂ))
    (by simp; positivity) 0 0
  have h2 : Integrable (fun u : E => Real.exp (-(1 / (2 * v)) * ‖u‖ ^ 2)) := by
    have := h.re
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [zero_mul, add_zero]
    rw [show (-((1 / (2 * v) : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2) = ((-(1 / (2 * v)) * ‖u‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]
    exact RCLike.ofReal_re _
  refine (h2.const_mul ((2 * Real.pi * v) ^ (-(d : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun u => ?_)
  simp only [gv]; congr 2; ring
lemma charFun_withDensity_gv {v : ℝ} (hv : 0 < v) (ξ : E) :
    ∫ u, (gv d v u : ℂ) * Complex.exp (⟪u, ξ⟫ * Complex.I) =
      Complex.exp (-(⟪ξ, (v • (1 : E →L[ℝ] E)) ξ⟫ / 2 : ℝ)) := by
  have hb : 0 < (((1 / (2 * v) : ℝ) : ℂ)).re := by simp; positivity
  have key := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb Complex.I ξ
  have e1 : ∀ u : E, (gv d v u : ℂ) * Complex.exp (⟪u, ξ⟫ * Complex.I) =
      (((2 * Real.pi * v) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((1 / (2 * v) : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 + Complex.I * (⟪ξ, u⟫ : ℂ)) := by
    intro u
    simp only [gv, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2; push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, key, finrank_euclideanSpace_fin]
  have h2 : (Real.pi : ℂ) / ((1 / (2 * v) : ℝ) : ℂ) = ((2 * Real.pi * v : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [h2, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity)]
  rw [show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]
lemma integral_gvNN_smul {v : ℝ} (hv : 0 < v) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : E → G) :
    ∫ u, F u ∂(volume.withDensity (fun u => ENNReal.ofReal (gv d v u))) =
      ∫ u, gv d v u • F u := by
  have hm : Measurable fun u : E => (gv d v u).toNNReal :=
    (gv_cont v).measurable.real_toNNReal
  show ∫ u, F u ∂(volume.withDensity (fun u => ((gv d v u).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hm]
  congr 1; funext u
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gv_pos hv u).le]
lemma gm_smul_one {v : ℝ} (hv : 0 < v) :
    gm (v • (1 : E →L[ℝ] E)) = volume.withDensity (fun u => ENNReal.ofReal (gv d v u)) := by
  have : IsFiniteMeasure (volume.withDensity (fun u : E => ENNReal.ofReal (gv d v u))) :=
    isFiniteMeasure_withDensity_ofReal (integrable_gv hv).2
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_gm (isPSD_smul_one hv.le), charFun, integral_gvNN_smul hv,
    ← charFun_withDensity_gv hv ξ]
  simp only [Complex.real_smul]
lemma integral_gm_smul_one {v : ℝ} (hv : 0 < v) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : E → G) :
    ∫ w, F w ∂gm (v • (1 : E →L[ℝ] E)) = ∫ u, gv d v u • F u := by
  rw [gm_smul_one hv, integral_gvNN_smul hv]
lemma norm_sq_smul_one {v : ℝ} (hv : 0 ≤ v) (z : E) :
    ‖sq (v • (1 : E →L[ℝ] E)) z‖ = Real.sqrt v * ‖z‖ := by
  have h := norm_sq_apply_sq (isPSD_smul_one hv) z
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_mul hv, Real.sqrt_sq (norm_nonneg _)]
lemma moment_gv {v : ℝ} (hv : 0 < v) (k : ℕ) :
    ∫ u, gv d v u * ‖u‖ ^ k = Real.sqrt v ^ k * mom d k := by
  have := integral_gm_smul_one hv (fun u : E => ‖u‖ ^ k)
  simp only [smul_eq_mul] at this
  rw [← this, integral_gm _ (by fun_prop), mom, ← integral_const_mul]
  congr 1; funext z
  rw [norm_sq_smul_one hv.le, mul_pow]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma integrable_gv_smul {v : ℝ} (hv : 0 < v) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G} (hF : Integrable F (gm (v • (1 : E →L[ℝ] E)))) :
    Integrable (fun u => gv d v u • F u) := by
  rw [gm_smul_one hv] at hF
  have hm : Measurable fun u : E => (gv d v u).toNNReal :=
    (gv_cont v).measurable.real_toNNReal
  have : (fun u : E => ENNReal.ofReal (gv d v u)) = fun u => ((gv d v u).toNNReal : ℝ≥0∞) := rfl
  rw [this, integrable_withDensity_iff_integrable_smul hm] at hF
  refine hF.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gv_pos hv u).le]
lemma integrable_gv_pow {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Integrable (fun u : E => gv d v u * ‖u‖ ^ k) :=
  integrable_gv_smul hv (integrable_norm_pow_gm _ k)
lemma hasFDerivAt_gv {v : ℝ} (hv : 0 < v) (u : E) :
    HasFDerivAt (gv d v) (-(gv d v u / v) • innerSL ℝ u) u := by
  have h1 := HasFDerivAt.mul_const (𝕜 := ℝ) ((hasFDerivAt_id u).norm_sq) (-(1 / (2 * v)))
  have h2 := (h1.exp).const_mul ((2 * Real.pi * v) ^ (-(d : ℝ) / 2))
  have e : (fun u : E => (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
      Real.exp (‖id u‖ ^ 2 * (-(1 / (2 * v))))) = gv d v := by
    funext u; simp only [gv, id]; congr 2; ring
  rw [e] at h2
  refine h2.congr_fderiv ?_
  ext w
  simp only [gv, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, nsmul_eq_mul]
  field_simp
  push_cast
  ring
noncomputable def g1 (d : ℕ) (v : ℝ) (e u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gv d v u * (⟪u, e⟫ / v)
noncomputable def g2 (d : ℕ) (v : ℝ) (e e' u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gv d v u * (⟪u, e⟫ * ⟪u, e'⟫ / v ^ 2 - ⟪e, e'⟫ / v)
lemma fderiv_gv_apply {v : ℝ} (hv : 0 < v) (u e : E) :
    fderiv ℝ (gv d v) u e = -g1 d v e u := by
  rw [(hasFDerivAt_gv hv u).fderiv]
  simp [g1, innerSL_apply_apply]; ring
lemma hasFDerivAt_g1 {v : ℝ} (hv : 0 < v) (e u : E) :
    HasFDerivAt (g1 d v e) (gv d v u • ((1 / v) • innerSL ℝ e) +
      (⟪u, e⟫ / v) • (-(gv d v u / v) • innerSL ℝ u)) u := by
  have h2 : HasFDerivAt (fun u : E => ⟪u, e⟫ / v) ((1 / v) • innerSL ℝ e) u := by
    have := ((innerSL ℝ e).hasFDerivAt (x := u)).mul_const (1 / v)
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    · ext w; simp [mul_comm]
    · simp [innerSL_apply_apply, real_inner_comm, div_eq_mul_inv]
  have := (hasFDerivAt_gv hv u).mul h2
  exact this
lemma fderiv_g1_apply {v : ℝ} (hv : 0 < v) (e u e' : E) :
    fderiv ℝ (g1 d v e) u e' = -g2 d v e' e u := by
  rw [(hasFDerivAt_g1 hv e u).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul, g2]
  rw [real_inner_comm e e']
  field_simp
  ring
lemma g2_symm (v : ℝ) (e e' u : E) : g2 d v e e' u = g2 d v e' e u := by
  simp only [g2]; rw [real_inner_comm e e', mul_comm ⟪u, e⟫]
lemma hasFDerivAt_g2 {v : ℝ} (hv : 0 < v) (e e' u : E) :
    HasFDerivAt (g2 d v e e') (gv d v u • ((1 / v ^ 2) • (⟪u, e⟫ • innerSL ℝ e' +
      ⟪u, e'⟫ • innerSL ℝ e)) + (⟪u, e⟫ * ⟪u, e'⟫ / v ^ 2 - ⟪e, e'⟫ / v) •
        (-(gv d v u / v) • innerSL ℝ u)) u := by
  have h2 : HasFDerivAt (fun u : E => ⟪u, e⟫ * ⟪u, e'⟫ / v ^ 2 - ⟪e, e'⟫ / v)
      ((1 / v ^ 2) • (⟪u, e⟫ • innerSL ℝ e' + ⟪u, e'⟫ • innerSL ℝ e)) u := by
    have ha : HasFDerivAt (fun u : E => ⟪u, e⟫) (innerSL ℝ e) u :=
      ((innerSL ℝ e).hasFDerivAt (x := u)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [real_inner_comm])
    have hb : HasFDerivAt (fun u : E => ⟪u, e'⟫) (innerSL ℝ e') u :=
      ((innerSL ℝ e').hasFDerivAt (x := u)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [real_inner_comm])
    have := ((ha.mul hb).mul_const (1 / v ^ 2)).sub_const (⟪e, e'⟫ / v)
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    · ext w; simp
    · simp [div_eq_mul_inv]
  exact (hasFDerivAt_gv hv u).mul h2
lemma norm_fderiv_g2_le {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    (u : E) : ‖fderiv ℝ (g2 d v e e') u‖ ≤
      gv d v u * (‖u‖ ^ 3 / v ^ 3 + 3 * ‖u‖ / v ^ 2) := by
  rw [(hasFDerivAt_g2 hv e e' u).fderiv]
  have hg := (gv_pos hv u).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  have i1 : |⟪u, e⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg u])
  have i2 : |⟪u, e'⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg u])
  have i3 : |⟪e, e'⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg e])
  have i4 : |⟪u, w⟫| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm _ _
  have i5 : |⟪e', w⟫| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg w])
  have i6 : |⟪e, w⟫| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg w])
  rw [Real.norm_eq_abs]
  have hu := norm_nonneg u; have hw := norm_nonneg w
  calc |gv d v u * (1 / v ^ 2 * (⟪u, e⟫ * ⟪e', w⟫ + ⟪u, e'⟫ * ⟪e, w⟫)) +
        (⟪u, e⟫ * ⟪u, e'⟫ / v ^ 2 - ⟪e, e'⟫ / v) * (-(gv d v u / v) * ⟪u, w⟫)|
      ≤ gv d v u * (1 / v ^ 2 * (‖u‖ * ‖w‖ + ‖u‖ * ‖w‖)) +
        (‖u‖ * ‖u‖ / v ^ 2 + 1 / v) * (gv d v u / v * (‖u‖ * ‖w‖)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        rotate_left
        · rw [abs_mul]
          gcongr
          · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < v ^ 2)]
              gcongr
            · rw [abs_div, abs_of_pos hv]; gcongr
          · rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hg, abs_of_pos hv]; gcongr
        · rw [abs_mul, abs_of_nonneg hg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / v ^ 2)]
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
    _ = gv d v u * (‖u‖ ^ 3 / v ^ 3 + 3 * ‖u‖ / v ^ 2) * ‖w‖ := by
        field_simp; ring
lemma abs_g2_le {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) (u : E) :
    |g2 d v e e' u| ≤ gv d v u * (‖u‖ ^ 2 / v ^ 2 + 1 / v) := by
  have hg := (gv_pos hv u).le
  have i1 : |⟪u, e⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg u])
  have i2 : |⟪u, e'⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg u])
  have i3 : |⟪e, e'⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg e])
  rw [g2, abs_mul, abs_of_nonneg hg]
  gcongr
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < v ^ 2)]
    gcongr
    rw [pow_two]; exact mul_le_mul i1 i2 (abs_nonneg _) (norm_nonneg _)
  · rw [abs_div, abs_of_pos hv]; gcongr
lemma abs_g1_le {v : ℝ} (hv : 0 < v) {e : E} (he : ‖e‖ ≤ 1) (u : E) :
    |g1 d v e u| ≤ gv d v u * (‖u‖ / v) := by
  have hg := (gv_pos hv u).le
  have i1 : |⟪u, e⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg u])
  rw [g1, abs_mul, abs_of_nonneg hg, abs_div, abs_of_pos hv]
  gcongr
lemma g1_cont (v : ℝ) (e : E) : Continuous (g1 d v e) := by
  unfold g1; have := gv_cont (d := d) v; fun_prop
lemma g2_cont (v : ℝ) (e e' : E) : Continuous (g2 d v e e') := by
  unfold g2; have := gv_cont (d := d) v; fun_prop
lemma integrable_g1 {v : ℝ} (hv : 0 < v) {e : E} (he : ‖e‖ ≤ 1) : Integrable (g1 d v e) := by
  refine ((integrable_gv_pow (d := d) hv 1).div_const v).mono' (g1_cont v e).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, pow_one, mul_div_assoc]; exact abs_g1_le hv he u
lemma integrable_g2 {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    Integrable (g2 d v e e') := by
  refine (((integrable_gv_pow (d := d) hv 2).div_const (v ^ 2)).add
    ((integrable_gv hv).div_const v)).mono' (g2_cont v e e').aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_g2_le hv he he' u).trans (le_of_eq ?_)
  simp only [Pi.add_apply]; ring
lemma integrable_mul_bdd' {f g : E → ℝ} (hf : Integrable f) (hg : Continuous g) {S : ℝ}
    (hS : ∀ y, |g y| ≤ S) : Integrable (fun u => f u * g u) :=
  hf.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hS y)
lemma ibp_g2' {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) {φ : E → ℝ}
    (hd1 : Differentiable ℝ φ) (hd2 : Differentiable ℝ (fderiv ℝ φ))
    (hc2 : Continuous (fderiv ℝ (fderiv ℝ φ)))
    {S S₁ S₂ : ℝ} (hS : ∀ y, |φ y| ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ φ y‖ ≤ S₁)
    (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ S₂) (x : E) :
    ∫ u, gv d v u * fderiv ℝ (fderiv ℝ φ) (x + u) e e' = ∫ u, g2 d v e e' u * φ (x + u) := by
  have hc1 : Continuous (fderiv ℝ φ) := hd2.continuous
  set g₁ : E → ℝ := fun u => fderiv ℝ φ (x + u) e'
  have hg₁ : ∀ u, HasFDerivAt g₁ ((fderiv ℝ (fderiv ℝ φ) (x + u)).flip e') u := by
    intro u
    have h := (hd2 (x + u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_add x)
    have := h.clm_apply (hasFDerivAt_const e' u)
    refine this.congr_fderiv ?_
    ext w; simp
  have hψ : ∀ u, HasFDerivAt (fun u => φ (x + u)) (fderiv ℝ φ (x + u)) u := fun u => by
    have ht : HasFDerivAt (fun u : E => x + u) (ContinuousLinearMap.id ℝ E) u :=
      (hasFDerivAt_id u).const_add x
    exact (hd1 (x + u)).hasFDerivAt.comp u ht
  have hcx : Continuous fun u : E => x + u := by fun_prop
  have hg1c : Continuous g₁ := (hc1.comp hcx).clm_apply continuous_const
  have hg1b : ∀ y, |g₁ y| ≤ S₁ * ‖e'‖ := fun y => by
    rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by gcongr; exact hS₁ _)
  have hψc : Continuous fun u => φ (x + u) := hd1.continuous.comp hcx
  have hψb : ∀ y, |φ (x + y)| ≤ S := fun y => hS _
  have step1 : ∫ u, gv d v u * fderiv ℝ g₁ u e = ∫ u, g1 d v e u * g₁ u := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
    · rw [← integral_neg]; congr 1; funext u
      rw [fderiv_gv_apply hv]; ring
    · simp_rw [fderiv_gv_apply hv]
      exact (integrable_mul_bdd' (integrable_g1 hv he) hg1c hg1b).neg.congr
        (Filter.Eventually.of_forall fun u => by simp [g₁])
    · simp_rw [(hg₁ _).fderiv]
      exact integrable_mul_bdd' (integrable_gv hv) (by
        have : Continuous fun u => fderiv ℝ (fderiv ℝ φ) (x + u) e e' :=
          ((hc2.comp hcx).clm_apply continuous_const).clm_apply continuous_const
        simpa using this) (S := S₂ * ‖e‖ * ‖e'‖) (fun y => by
          rw [← Real.norm_eq_abs]
          simp only [ContinuousLinearMap.flip_apply]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr; exact hS₂ _)
    · exact integrable_mul_bdd' (integrable_gv hv) hg1c hg1b
    · exact fun u _ => (hasFDerivAt_gv hv u).differentiableAt
    · exact fun u _ => (hg₁ u).differentiableAt
  have step2 : ∫ u, g1 d v e u * fderiv ℝ (fun u => φ (x + u)) u e' =
      ∫ u, g2 d v e e' u * φ (x + u) := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
    · rw [← integral_neg]; congr 1; funext u
      rw [fderiv_g1_apply hv, g2_symm]; ring
    · simp_rw [fderiv_g1_apply hv]
      exact (integrable_mul_bdd' (integrable_g2 hv he' he) hψc
        hψb).neg.congr (Filter.Eventually.of_forall fun u => by simp)
    · simp_rw [(hψ _).fderiv]
      exact integrable_mul_bdd' (integrable_g1 hv he) hg1c hg1b
    · exact integrable_mul_bdd' (integrable_g1 hv he) hψc hψb
    · exact fun u _ => (hasFDerivAt_g1 hv e u).differentiableAt
    · exact fun u _ => (hψ u).differentiableAt
  have e1 : ∀ u, fderiv ℝ g₁ u e = fderiv ℝ (fderiv ℝ φ) (x + u) e e' := fun u => by
    rw [(hg₁ u).fderiv]; simp
  have e2 : ∀ u, fderiv ℝ (fun u => φ (x + u)) u e' = g₁ u := fun u => by
    rw [(hψ u).fderiv]
  simp_rw [← e1, step1]
  simp_rw [← e2, step2]
lemma ibp_g2 {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) {S S₁ S₂ : ℝ} (hS : ∀ y, |φ y| ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ φ y‖ ≤ S₁)
    (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ S₂) (x : E) :
    ∫ u, gv d v u * fderiv ℝ (fderiv ℝ φ) (x + u) e e' = ∫ u, g2 d v e e' u * φ (x + u) :=
  ibp_g2' hv he he' (hφ.differentiable (by norm_num))
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    ((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)) hS hS₁ hS₂ x
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma gv_mul_pow_le {v : ℝ} (hv : 0 < v) (k : ℕ) (u : E) :
    gv d v u * ‖u‖ ^ k ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * (1 + k.factorial * (2 * v) ^ k) := by
  have hy : 0 ≤ ‖u‖ ^ 2 / (2 * v) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := ‖u‖ ^ 2 / (2 * v)) hy k
  have hk : ‖u‖ ^ k ≤ 1 + ‖u‖ ^ (2 * k) := by
    rcases le_total ‖u‖ 1 with h | h
    · have := pow_le_one₀ (norm_nonneg u) h (n := k); linarith [pow_nonneg (norm_nonneg u) (2 * k)]
    · have : ‖u‖ ^ k ≤ ‖u‖ ^ (2 * k) := pow_le_pow_right₀ h (by omega)
      linarith [pow_nonneg (norm_nonneg u) (2 * k)]
  have hC : 0 < (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by positivity
  unfold gv
  rw [mul_assoc]
  gcongr
  have hexp : Real.exp (-‖u‖ ^ 2 / (2 * v)) = (Real.exp (‖u‖ ^ 2 / (2 * v)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp]
  have hpos := Real.exp_pos (‖u‖ ^ 2 / (2 * v))
  rw [inv_mul_le_iff₀ hpos]
  have h2 : ‖u‖ ^ (2 * k) ≤ k.factorial * (2 * v) ^ k * Real.exp (‖u‖ ^ 2 / (2 * v)) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    rw [pow_mul]; nlinarith [h1]
  nlinarith [Real.add_one_le_exp (‖u‖ ^ 2 / (2 * v)), Nat.factorial_pos k]
lemma g2_bdd {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ∃ S, ∀ u, |g2 d v e e' u| ≤ S := by
  refine ⟨(2 * Real.pi * v) ^ (-(d : ℝ) / 2) * (1 + (2).factorial * (2 * v) ^ 2) / v ^ 2 +
    (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * (1 + (0).factorial * (2 * v) ^ 0) / v, fun u => ?_⟩
  refine (abs_g2_le hv he he' u).trans ?_
  have a := gv_mul_pow_le (d := d) hv 2 u
  have b := gv_mul_pow_le (d := d) hv 0 u
  rw [pow_zero, mul_one] at b
  have e1 : gv d v u * (‖u‖ ^ 2 / v ^ 2 + 1 / v) = gv d v u * ‖u‖ ^ 2 / v ^ 2 + gv d v u / v := by
    ring
  rw [e1]
  exact add_le_add (div_le_div_of_nonneg_right a (by positivity))
    (div_le_div_of_nonneg_right (by simpa using b) hv.le)
lemma g2_lip {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ∃ L, 0 ≤ L ∧ ∀ y z, ‖g2 d v e e' y - g2 d v e e' z‖ ≤ L * ‖y - z‖ := by
  set K := (2 * Real.pi * v) ^ (-(d : ℝ) / 2)
  refine ⟨K * (1 + (3).factorial * (2 * v) ^ 3) / v ^ 3 +
    3 * (K * (1 + (1).factorial * (2 * v) ^ 1)) / v ^ 2, by positivity, fun y z => ?_⟩
  have hb : ∀ u, ‖fderiv ℝ (g2 d v e e') u‖ ≤ K * (1 + (3).factorial * (2 * v) ^ 3) / v ^ 3 +
      3 * (K * (1 + (1).factorial * (2 * v) ^ 1)) / v ^ 2 := fun u => by
    refine (norm_fderiv_g2_le hv he he' u).trans ?_
    have a := gv_mul_pow_le (d := d) hv 3 u
    have b := gv_mul_pow_le (d := d) hv 1 u
    rw [pow_one] at b
    have e1 : gv d v u * (‖u‖ ^ 3 / v ^ 3 + 3 * ‖u‖ / v ^ 2) =
        gv d v u * ‖u‖ ^ 3 / v ^ 3 + 3 * (gv d v u * ‖u‖) / v ^ 2 := by ring
    rw [e1]
    exact add_le_add (div_le_div_of_nonneg_right a (by positivity))
      (div_le_div_of_nonneg_right (by simp only [K]; linarith) (by positivity))
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun u _ => (hasFDerivAt_g2 hv e e' u).differentiableAt) (fun u _ => hb u) convex_univ
    (Set.mem_univ z) (Set.mem_univ y)
  exact this
instance (B : E →L[ℝ] E) : IsProbabilityMeasure (gm B) := by unfold gm; infer_instance
lemma gm_map_neg {B : E →L[ℝ] E} (hB : IsPSD B) : (gm B).map (fun w => -w) = gm B := by
  have : IsProbabilityMeasure ((gm B).map (fun w : E => -w)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun, integral_map (by fun_prop) (by fun_prop)]
  have : ∀ x : E, Complex.exp (↑⟪-x, ξ⟫ * Complex.I) = Complex.exp (↑⟪x, -ξ⟫ * Complex.I) := by
    intro x; simp [inner_neg_left, inner_neg_right]
  simp_rw [this]
  rw [← charFun, charFun_gm hB, charFun_gm hB]
  simp [inner_neg_left, inner_neg_right]
lemma integral_gm_neg {B : E →L[ℝ] E} (hB : IsPSD B) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G} (hF : Continuous F) :
    ∫ w, F (-w) ∂gm B = ∫ w, F w ∂gm B := by
  conv_rhs => rw [← gm_map_neg hB]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
lemma Pg_D2 (B : E →L[ℝ] E) {χ : E → ℝ} (h1 : Differentiable ℝ χ)
    (h2 : Differentiable ℝ (fderiv ℝ χ)) (h3 : Continuous (fderiv ℝ (fderiv ℝ χ)))
    {S S₁ S₂ : ℝ} (hS : ∀ y, ‖χ y‖ ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ χ y‖ ≤ S₁)
    (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ S₂) :
    Differentiable ℝ (Pg B χ) ∧ fderiv ℝ (Pg B χ) = Pg B (fderiv ℝ χ) ∧
      Differentiable ℝ (fderiv ℝ (Pg B χ)) ∧
      fderiv ℝ (fderiv ℝ (Pg B χ)) = Pg B (fderiv ℝ (fderiv ℝ χ)) := by
  have d1 := fun x => hasFDerivAt_Pg h1 h2.continuous hS₁ hS B x
  have e1 : fderiv ℝ (Pg B χ) = Pg B (fderiv ℝ χ) := fderiv_Pg h1 h2.continuous hS₁ hS B
  have d2 := fun x => hasFDerivAt_Pg h2 h3 hS₂ hS₁ B x
  refine ⟨fun x => (d1 x).differentiableAt, e1, ?_, ?_⟩
  · rw [e1]; exact fun x => (d2 x).differentiableAt
  · rw [e1]; exact fderiv_Pg h2 h3 hS₂ hS₁ B
lemma bound_D2_gen {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : V → F}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχs : HasCompactSupport χ) :
    ∃ S₂, ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ S₂ := by
  obtain ⟨S, hS⟩ := (hχ.continuous_iteratedFDeriv (m := 2)
    (by exact WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hχs.iteratedFDeriv (𝕜 := ℝ) 2)
  refine ⟨S, fun y => ?_⟩
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hS y
lemma test_bounds {χ : E → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχs : HasCompactSupport χ) :
    Differentiable ℝ χ ∧ Differentiable ℝ (fderiv ℝ χ) ∧ Continuous (fderiv ℝ (fderiv ℝ χ)) ∧
      ∃ S S₁ S₂, (∀ y, ‖χ y‖ ≤ S) ∧ (∀ y, ‖fderiv ℝ χ y‖ ≤ S₁) ∧
        ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ S₂ := by
  have c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ χ) :=
    hχ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact WithTop.coe_le_coe.2 le_top)
  have c2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ χ)) :=
    (contDiff_infty_iff_fderiv.1 c1).2
  have k1 : HasCompactSupport (fderiv ℝ χ) := hχs.fderiv (𝕜 := ℝ)
  obtain ⟨S, hS⟩ := hχ.continuous.bounded_above_of_compact_support hχs
  obtain ⟨S₁, hS₁⟩ := c1.continuous.bounded_above_of_compact_support k1
  obtain ⟨S₂, hS₂⟩ := bound_D2_gen hχ hχs
  exact ⟨hχ.differentiable (by simp), c1.differentiable (by simp), c2.continuous,
    S, S₁, S₂, hS, hS₁, hS₂⟩
lemma integral_mul_Pg_comm {B : E →L[ℝ] E} (hB : IsPSD B) {g χ : E → ℝ} (hgc : Continuous g)
    (hχc : Continuous χ) (hgi : Integrable g) (hχi : Integrable χ) {Sg Sχ : ℝ}
    (hSg : ∀ y, ‖g y‖ ≤ Sg) (hSχ : ∀ y, ‖χ y‖ ≤ Sχ) :
    ∫ u, g u * Pg B χ u = ∫ u, χ u * Pg B g u := by
  simp only [Pg]
  simp_rw [← integral_const_mul]
  have i1 : Integrable (Function.uncurry fun (u w : E) => g u * χ (u + w))
      (volume.prod (gm B)) := by
    refine Integrable.mono' (hgi.norm.mul_prod (integrable_const Sχ)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : E × E => g z.1 * χ (z.1 + z.2)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul]
      exact mul_le_mul_of_nonneg_left (hSχ _) (norm_nonneg _)
  rw [integral_integral_swap i1]
  have e1 : ∀ w : E, ∫ u, g u * χ (u + w) = ∫ u, g (u - w) * χ u := fun w => by
    rw [← integral_add_right_eq_self (μ := volume) (fun u => g (u - w) * χ u) w]
    simp
  simp_rw [e1]
  have i2 : Integrable (Function.uncurry fun (w u : E) => g (u - w) * χ u)
      ((gm B).prod volume) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hχi.norm.const_mul Sg)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : E × E => g (z.2 - z.1) * χ z.2).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (hSg _) (norm_nonneg _)
  rw [integral_integral_swap i2]
  congr 1; funext u
  have := integral_gm_neg hB (F := fun w => g (u + w)) (by fun_prop)
  simp only [← sub_eq_add_neg] at this
  rw [integral_mul_const, this, mul_comm, integral_const_mul]
lemma g2_norm_bdd {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ∃ S, ∀ u, ‖g2 d v e e' u‖ ≤ S := by
  obtain ⟨S, hS⟩ := g2_bdd hv he he'
  exact ⟨S, fun u => by rw [Real.norm_eq_abs]; exact hS u⟩
lemma g2_semigroup {v v' : ℝ} (hv' : 0 < v') (hvv : v' ≤ v) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) : g2 d v e e' = Pg ((v - v') • (1 : E →L[ℝ] E)) (g2 d v' e e') := by
  have hv : 0 < v := lt_of_lt_of_le hv' hvv
  set C : E →L[ℝ] E := (v - v') • (1 : E →L[ℝ] E)
  have hC : IsPSD C := isPSD_smul_one (sub_nonneg.2 hvv)
  obtain ⟨S', hS'⟩ := g2_norm_bdd hv' he he'
  have hc' := g2_cont (d := d) v' e e'
  have k2c : Continuous (Pg C (g2 d v' e e')) := continuous_Pg hc' hS' C
  have hD : Continuous fun u => g2 d v e e' u - Pg C (g2 d v' e e') u :=
    (g2_cont v e e').sub k2c
  suffices h : (fun u => g2 d v e e' u - Pg C (g2 d v' e e') u) = fun _ => 0 by
    funext u; exact sub_eq_zero.1 (congrFun h u)
  rw [← Continuous.ae_eq_iff_eq volume hD continuous_const]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hD.locallyIntegrable fun χ hχ hχs => ?_
  obtain ⟨d1, d2, c2, S, S₁, S₂, hS, hS₁, hS₂⟩ := test_bounds hχ hχs
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hSabs : ∀ y, |χ y| ≤ S := fun y => by rw [← Real.norm_eq_abs]; exact hS y
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (integrable_mul_bdd' hχi (g2_cont v e e') (fun y => by
    rw [← Real.norm_eq_abs]; exact (g2_norm_bdd hv he he').choose_spec y))
    (integrable_mul_bdd' hχi k2c (fun y => by
      rw [← Real.norm_eq_abs]; exact Pg_norm_le hS' C y)), sub_eq_zero]
  set T : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e').comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) e)
  set ψ : E → ℝ := fun y => fderiv ℝ (fderiv ℝ χ) y e e'
  have hψT : ψ = fun y => T (fderiv ℝ (fderiv ℝ χ) y) := rfl
  have hψc : Continuous ψ := (c2.clm_apply continuous_const).clm_apply continuous_const
  have hψb : ∀ y, ‖ψ y‖ ≤ S₂ * ‖e‖ * ‖e'‖ := fun y => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hS₂ y)
  have L1 : ∫ u, χ u * g2 d v e e' u = Pg (v • (1 : E →L[ℝ] E)) ψ 0 := by
    rw [Pg, integral_gm_smul_one hv]
    have := ibp_g2' hv he he' d1 d2 c2 hSabs hS₁ hS₂ 0
    simp only [zero_add] at this
    simp only [zero_add, smul_eq_mul, ψ, this]
    congr 1; funext u; ring
  have hsplit : v • (1 : E →L[ℝ] E) = v' • (1 : E →L[ℝ] E) + C := by
    ext x i; simp [C]; ring
  rw [L1, hsplit, Pg_add (isPSD_smul_one hv'.le) hC hψc hψb, Pg, integral_gm_smul_one hv']
  obtain ⟨p1, p2, p3, p4⟩ := Pg_D2 C d1 d2 c2 hS hS₁ hS₂
  have hPψ : ∀ y, Pg C ψ y = fderiv ℝ (fderiv ℝ (Pg C χ)) y e e' := fun y => by
    rw [p4]
    have i1 := integrable_Pg (F := E →L[ℝ] E →L[ℝ] ℝ) c2 hS₂ C y
    simp only [Pg, ψ]
    rw [ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply
      (i1.apply_continuousLinearMap e)]
  have hp3c : Continuous (fderiv ℝ (fderiv ℝ (Pg C χ))) := by rw [p4]; exact continuous_Pg c2 hS₂ C
  have ib := ibp_g2' hv' he he' p1 p3 hp3c (S := S) (S₁ := S₁) (S₂ := S₂)
    (fun y => by rw [← Real.norm_eq_abs]; exact Pg_norm_le hS C y)
    (fun y => by rw [p2]; exact Pg_norm_le hS₁ C y)
    (fun y => by rw [p4]; exact Pg_norm_le hS₂ C y) 0
  simp only [zero_add] at ib
  simp only [zero_add, smul_eq_mul, hPψ, ib]
  exact integral_mul_Pg_comm hC (g2_cont v' e e') d1.continuous (integrable_g2 hv' he he') hχi hS' hS
end EthierKurtz.AN
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EthierKurtz.AN
lemma rpow_sub_one_mul (W : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) : W ^ (p - 1) * W = W ^ p := by
  conv_rhs => rw [show p = (p - 1) + 1 by ring]
  rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
lemma jensen_w {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 < p)
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ p ≤ (∫⁻ x, a x ∂μ) ^ (p - 1) * ∫⁻ x, a x * b x ^ p ∂μ := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  set q := Real.conjExponent p
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have e1 : ∀ x, a x * b x = (a x ^ (1 / p) * b x) * a x ^ (1 / q) := fun x => by
    rw [mul_comm (a x ^ (1 / p)) (b x), mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
      (by positivity) (by positivity), show 1 / p + 1 / q = 1 by
        simpa [one_div] using hpq.inv_add_inv_eq_one, ENNReal.rpow_one, mul_comm]
  have e2 : ∀ x, (a x ^ (1 / p) * b x) ^ p = a x * b x ^ p := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      show 1 / p * p = 1 by field_simp, ENNReal.rpow_one]
  have e3 : ∀ x, (a x ^ (1 / q)) ^ q = a x := fun x => by
    rw [← ENNReal.rpow_mul, show 1 / q * q = 1 by field_simp, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun x => a x ^ (1 / p) * b x) (g := fun x => a x ^ (1 / q))
    ((ha.pow_const _).mul hb) (ha.pow_const _)
  simp only [Pi.mul_apply, e2, e3] at h
  simp_rw [e1]
  calc (∫⁻ x, a x ^ (1 / p) * b x * a x ^ (1 / q) ∂μ) ^ p
      ≤ ((∫⁻ x, a x * b x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, a x ∂μ) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ x, a x ∂μ) ^ (p - 1) * ∫⁻ x, a x * b x ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 1 / p * p = 1 by field_simp, ENNReal.rpow_one, mul_comm]
        congr 2
        rw [hpq.conjugate_eq]; field_simp [hpq.sub_one_ne_zero]
lemma conv_Lp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    (ν : Measure E) [SFinite ν] {p : ℝ} (hp : 1 < p) {w Ψ : E → ℝ≥0∞} (hw : Measurable w)
    (hΨ : Measurable Ψ) :
    ∫⁻ x, (∫⁻ u, w u * Ψ (x + u) ∂ν) ^ p ∂μ ≤ (∫⁻ u, w u ∂ν) ^ p * ∫⁻ x, Ψ x ^ p ∂μ := by
  calc ∫⁻ x, (∫⁻ u, w u * Ψ (x + u) ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ u, w u ∂ν) ^ (p - 1) * ∫⁻ u, w u * Ψ (x + u) ^ p ∂ν ∂μ :=
        lintegral_mono fun x => jensen_w ν hp hw.aemeasurable
          (hΨ.comp (measurable_const.add measurable_id)).aemeasurable
    _ = (∫⁻ u, w u ∂ν) ^ (p - 1) * ∫⁻ u, ∫⁻ x, w u * Ψ (x + u) ^ p ∂μ ∂ν := by
        rw [lintegral_const_mul _ ?_]
        · rw [lintegral_lintegral_swap]
          exact ((hw.comp measurable_snd).mul ((hΨ.comp measurable_add).pow_const p)).aemeasurable
        · exact ((hw.comp measurable_snd).mul
            ((hΨ.comp measurable_add).pow_const p)).lintegral_prod_right'
    _ = (∫⁻ u, w u ∂ν) ^ p * ∫⁻ x, Ψ x ^ p ∂μ := by
        have : ∀ u, ∫⁻ x, w u * Ψ (x + u) ^ p ∂μ = w u * ∫⁻ x, Ψ x ^ p ∂μ := fun u => by
          have hm : Measurable fun x : E => Ψ (x + u) ^ p :=
            (hΨ.comp (measurable_id.add measurable_const)).pow_const p
          rw [lintegral_const_mul _ hm]
          congr 1
          exact lintegral_add_right_eq_self (fun x => Ψ x ^ p) u
        simp_rw [this]
        rw [lintegral_mul_const _ hw, ← mul_assoc, rpow_sub_one_mul _ hp.le]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma ibp_g1 {v : ℝ} (hv : 0 < v) {e : E} (he : ‖e‖ ≤ 1) {φ : E → ℝ}
    (hd1 : Differentiable ℝ φ) (hc1 : Continuous (fderiv ℝ φ))
    {S S₁ : ℝ} (hS : ∀ y, |φ y| ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ φ y‖ ≤ S₁) (x : E) :
    ∫ u, gv d v u * fderiv ℝ φ (x + u) e = ∫ u, g1 d v e u * φ (x + u) := by
  have hψ : ∀ u, HasFDerivAt (fun u => φ (x + u)) (fderiv ℝ φ (x + u)) u := fun u => by
    have ht : HasFDerivAt (fun u : E => x + u) (ContinuousLinearMap.id ℝ E) u :=
      (hasFDerivAt_id u).const_add x
    exact (hd1 (x + u)).hasFDerivAt.comp u ht
  have hcx : Continuous fun u : E => x + u := by fun_prop
  have hψc : Continuous fun u => φ (x + u) := hd1.continuous.comp hcx
  have hψb : ∀ y, |φ (x + y)| ≤ S := fun y => hS _
  have hdc : Continuous fun u => fderiv ℝ φ (x + u) e := (hc1.comp hcx).clm_apply continuous_const
  have hdb : ∀ y, |fderiv ℝ φ (x + y) e| ≤ S₁ * ‖e‖ := fun y => by
    rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by gcongr; exact hS₁ _)
  have e1 : ∀ u, fderiv ℝ (fun u => φ (x + u)) u e = fderiv ℝ φ (x + u) e := fun u => by
    rw [(hψ u).fderiv]
  simp_rw [← e1]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
  · rw [← integral_neg]; congr 1; funext u
    rw [fderiv_gv_apply hv]; ring
  · simp_rw [fderiv_gv_apply hv]
    exact (integrable_mul_bdd' (integrable_g1 hv he) hψc hψb).neg.congr
      (Filter.Eventually.of_forall fun u => by simp)
  · simp_rw [e1]
    exact integrable_mul_bdd' (integrable_gv hv) hdc hdb
  · exact integrable_mul_bdd' (integrable_gv hv) hψc hψb
  · exact fun u _ => (hasFDerivAt_gv hv u).differentiableAt
  · exact fun u _ => (hψ u).differentiableAt
lemma lint_g1 {v : ℝ} (hv : 0 < v) {e : E} (he : ‖e‖ ≤ 1) :
    ∫⁻ u, ‖g1 d v e u‖ₑ ≤ ENNReal.ofReal (mom d 1 / Real.sqrt v) := by
  calc ∫⁻ u, ‖g1 d v e u‖ₑ ≤ ∫⁻ u, ENNReal.ofReal (gv d v u * ‖u‖ ^ 1 / v) := by
        refine lintegral_mono fun u => ?_
        rw [Real.enorm_eq_ofReal_abs, pow_one, mul_div_assoc]
        exact ENNReal.ofReal_le_ofReal (abs_g1_le hv he u)
    _ = ENNReal.ofReal (∫ u, gv d v u * ‖u‖ ^ 1 / v) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_gv_pow hv 1).div_const v)
          (Filter.Eventually.of_forall fun u => by
            have := (gv_pos hv u).le; positivity)).symm
    _ = ENNReal.ofReal (mom d 1 / Real.sqrt v) := by
        rw [integral_div, moment_gv hv 1, pow_one]
        congr 1
        have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
        rw [div_eq_div_iff hv.ne' hs.ne']
        linear_combination (mom d 1) * Real.mul_self_sqrt hv.le
lemma lint_gv {v : ℝ} (hv : 0 < v) : ∫⁻ u, ENNReal.ofReal (gv d v u) = 1 := by
  have h := gm_smul_one (d := d) hv
  have : (gm (v • (1 : E →L[ℝ] E))) Set.univ = 1 := measure_univ
  rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this
lemma Pg_D1_Lp {B : E →L[ℝ] E} (hB : IsPSD B) {v : ℝ} (hv : 0 < v) {e : E} (he : ‖e‖ ≤ 1)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, ‖Pg (B + v • (1 : E →L[ℝ] E)) (fun y => fderiv ℝ ψ y e) x‖ₑ ^ p ≤
      ENNReal.ofReal (mom d 1 / Real.sqrt v) ^ p * ∫⁻ x, ‖ψ x‖ₑ ^ p := by
  obtain ⟨d1, d2, c2, S, S₁, S₂, hS, hS₁, hS₂⟩ := test_bounds hψ hψs
  have hc1 : Continuous (fderiv ℝ ψ) := d2.continuous
  have hDc : Continuous fun y => fderiv ℝ ψ y e := hc1.clm_apply continuous_const
  have hDb : ∀ y, ‖fderiv ℝ ψ y e‖ ≤ S₁ * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hS₁ _)
  set Φ : E → ℝ≥0∞ := fun x' => ∫⁻ u, ‖g1 d v e u‖ₑ * ‖ψ (x' + u)‖ₑ
  have hΦ : Measurable Φ := by
    have : Measurable fun q : E × E => ‖g1 d v e q.2‖ₑ * ‖ψ (q.1 + q.2)‖ₑ :=
      ((g1_cont v e).comp continuous_snd).measurable.enorm.mul
        (d1.continuous.comp (continuous_fst.add continuous_snd)).measurable.enorm
    exact this.lintegral_prod_right'
  have hpt : ∀ x, ‖Pg (B + v • (1 : E →L[ℝ] E)) (fun y => fderiv ℝ ψ y e) x‖ₑ ≤
      ∫⁻ w, (fun _ => (1 : ℝ≥0∞)) w * Φ (x + w) ∂gm B := by
    intro x
    rw [Pg_add hB (isPSD_smul_one hv.le) hDc hDb x]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    rw [one_mul]
    have e1 : Pg (v • (1 : E →L[ℝ] E)) (fun y => fderiv ℝ ψ y e) (x + w) =
        ∫ u, g1 d v e u * ψ (x + w + u) := by
      simp only [Pg]
      rw [integral_gm_smul_one hv]
      simp only [smul_eq_mul]
      exact ibp_g1 hv he d1 hc1 (fun y => (Real.norm_eq_abs _).symm.le.trans (hS y)) hS₁ (x + w)
    rw [e1]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp only [Φ, enorm_mul]
  calc ∫⁻ x, ‖Pg (B + v • (1 : E →L[ℝ] E)) (fun y => fderiv ℝ ψ y e) x‖ₑ ^ p
      ≤ ∫⁻ x, (∫⁻ w, (fun _ => (1 : ℝ≥0∞)) w * Φ (x + w) ∂gm B) ^ p :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) (by linarith)
    _ ≤ (∫⁻ w, (fun _ => (1 : ℝ≥0∞)) w ∂gm B) ^ p * ∫⁻ x, Φ x ^ p :=
        conv_Lp volume (gm B) hp measurable_const hΦ
    _ = ∫⁻ x, (∫⁻ u, ‖g1 d v e u‖ₑ * ‖ψ (x + u)‖ₑ) ^ p := by
        simp [Φ]
    _ ≤ (∫⁻ u, ‖g1 d v e u‖ₑ) ^ p * ∫⁻ x, ‖ψ x‖ₑ ^ p :=
        conv_Lp volume volume hp (g1_cont v e).measurable.enorm d1.continuous.measurable.enorm
    _ ≤ ENNReal.ofReal (mom d 1 / Real.sqrt v) ^ p * ∫⁻ x, ‖ψ x‖ₑ ^ p := by
        gcongr
        exact lint_g1 hv he
lemma gv_le_max {v : ℝ} (hv : 0 < v) (u : E) : gv d v u ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
  unfold gv
  have h1 : 0 ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have h2 : Real.exp (-‖u‖ ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ ‖u‖ ^ 2 / (2 * v) := by positivity
    rw [neg_div]; linarith)
  calc (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * v))
      ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h2 h1
    _ = _ := mul_one _
lemma Pg_sup {B : E →L[ℝ] E} (hB : IsPSD B) {v : ℝ} (hv : 0 < v) {ψ : E → ℝ}
    (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) {p : ℝ} (hp : 1 < p) (x : E) :
    ‖Pg (B + v • (1 : E →L[ℝ] E)) ψ x‖ₑ ≤
      (∫⁻ y, ‖ψ y‖ₑ ^ p) ^ (1 / p) * ENNReal.ofReal ((2 * Real.pi * v) ^ (-(d : ℝ) / 2)) ^ (1 / p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  set q := Real.conjExponent p
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  set G := ENNReal.ofReal ((2 * Real.pi * v) ^ (-(d : ℝ) / 2))
  set K := (∫⁻ y, ‖ψ y‖ₑ ^ p) ^ (1 / p) * G ^ (1 / p)
  have hφ : ∀ x', ‖Pg (v • (1 : E →L[ℝ] E)) ψ x'‖ₑ ≤ K := by
    intro x'
    have e1 : Pg (v • (1 : E →L[ℝ] E)) ψ x' = ∫ u, gv d v u * ψ (x' + u) := by
      simp only [Pg]; rw [integral_gm_smul_one hv]; simp only [smul_eq_mul]
    rw [e1]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have e2 : ∀ u, ‖gv d v u * ψ (x' + u)‖ₑ =
        ((fun u => ‖ψ (x' + u)‖ₑ) * fun u => ENNReal.ofReal (gv d v u)) u := fun u => by
      simp only [Pi.mul_apply, enorm_mul, Real.enorm_eq_ofReal (gv_pos hv u).le, mul_comm]
    simp_rw [e2]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (hψ.comp (by fun_prop : Continuous fun u : E => x' + u)).measurable.enorm.aemeasurable
      (gv_cont v).measurable.ennreal_ofReal.aemeasurable).trans ?_
    simp only [Function.comp_apply]
    rw [lintegral_add_left_eq_self (fun u => ‖ψ u‖ₑ ^ p) x']
    show _ ≤ (∫⁻ y, ‖ψ y‖ₑ ^ p) ^ (1 / p) * G ^ (1 / p)
    gcongr
    calc (∫⁻ u, ENNReal.ofReal (gv d v u) ^ q) ^ (1 / q)
        ≤ (G ^ (q - 1)) ^ (1 / q) := by
          gcongr
          calc ∫⁻ u, ENNReal.ofReal (gv d v u) ^ q
              = ∫⁻ u, ENNReal.ofReal (gv d v u) ^ (q - 1) * ENNReal.ofReal (gv d v u) := by
                congr 1; funext u; rw [rpow_sub_one_mul _ hq1]
            _ ≤ ∫⁻ u, G ^ (q - 1) * ENNReal.ofReal (gv d v u) := by
                gcongr with u
                exact ENNReal.ofReal_le_ofReal (gv_le_max hv u)
            _ = G ^ (q - 1) := by
                rw [lintegral_const_mul _ (gv_cont v).measurable.ennreal_ofReal, lint_gv hv,
                  mul_one]
      _ = G ^ (1 / p) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          have := hpq.inv_add_inv_eq_one
          have hq0 : q ≠ 0 := hpq.symm.ne_zero
          field_simp
          field_simp at this
          linarith
  rw [Pg_add hB (isPSD_smul_one hv.le) hψ hS x]
  have hS' : ∀ y, ‖Pg (v • (1 : E →L[ℝ] E)) ψ y‖ ≤ S := fun y => Pg_norm_le hS _ y
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ w, ‖Pg (v • (1 : E →L[ℝ] E)) ψ (x + w)‖ₑ ∂gm B ≤ ∫⁻ w, K ∂gm B :=
        lintegral_mono fun w => hφ _
    _ = K := by simp
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
noncomputable def kern (a₀ : ℝ → E →L[ℝ] E) (c : ℝ) (e e' : E) (t s : ℝ) (u : E) : ℝ :=
  Pg (Aint a₀ t s - (c * (s - t) / 2) • (1 : E →L[ℝ] E)) (g2 d (c * (s - t) / 2) e e') u
lemma kern_eq (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {t s : ℝ} (hts : t < s) {v' : ℝ} (hv' : 0 < v') (hv'' : v' ≤ c * (s - t)) :
    kern a₀ c e e' t s = Pg (Aint a₀ t s - v' • (1 : E →L[ℝ] E)) (g2 d v' e e') := by
  have hsg : 0 < s - t := sub_pos.2 hts
  have hv : 0 < c * (s - t) / 2 := by positivity
  funext u
  rcases le_total v' (c * (s - t) / 2) with h | h
  · obtain ⟨S, hS⟩ := g2_norm_bdd hv' he he'
    rw [kern, g2_semigroup hv' h he he', ← Pg_add (Aint_sub_psd ha hc.le hts.le (by linarith))
      (isPSD_smul_one (sub_nonneg.2 h)) (g2_cont v' e e') hS]
    congr 1; ext x i; simp; ring
  · obtain ⟨S, hS⟩ := g2_norm_bdd hv he he'
    rw [kern, g2_semigroup (v := v') hv h he he', ← Pg_add (Aint_sub_psd ha hc.le hts.le hv'')
      (isPSD_smul_one (sub_nonneg.2 h)) (g2_cont _ e e') hS]
    congr 1; ext x i; simp; ring
lemma Pg_close_v (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {t₁ s₁ t₂ s₂ v' : ℝ}
    (hab : max t₁ t₂ ≤ min s₁ s₂) (hv : v' ≤ c * (min s₁ s₂ - max t₁ t₂))
    {ψ : E → ℝ} (hcψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y z, ‖ψ y - ψ z‖ ≤ L * ‖y - z‖) (x₁ x₂ : E) :
    ‖Pg (Aint a₀ t₁ s₁ - v' • (1 : E →L[ℝ] E)) ψ x₁ -
        Pg (Aint a₀ t₂ s₂ - v' • (1 : E →L[ℝ] E)) ψ x₂‖ ≤
      2 * (L * (Real.sqrt (M * (|t₁ - t₂| + |s₁ - s₂|)) * mom d 1)) + L * ‖x₁ - x₂‖ := by
  have hm1 : 0 ≤ mom d 1 := mom_nonneg 1
  have kmax : ∀ x y : ℝ, max x y - x ≤ |x - y| := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_sub_comm]; exact le_abs_self _
    · rw [max_eq_left h]; simp
  have kmin : ∀ x y : ℝ, x - min x y ≤ |x - y| := fun x y => by
    rcases le_total x y with h | h
    · rw [min_eq_left h]; simp
    · rw [min_eq_right h]; exact le_abs_self _
  set a := max t₁ t₂
  set b := min s₁ s₂
  have ha1 : t₁ ≤ a := le_max_left _ _
  have ha2 : t₂ ≤ a := le_max_right _ _
  have hb1 : b ≤ s₁ := min_le_left _ _
  have hb2 : b ≤ s₂ := min_le_right _ _
  set B₀ := Aint a₀ a b - v' • (1 : E →L[ℝ] E)
  have hB₀ : IsPSD B₀ := Aint_sub_psd ha hc hab hv
  set C₁ := Aint a₀ t₁ a + Aint a₀ b s₁
  set C₂ := Aint a₀ t₂ a + Aint a₀ b s₂
  have hC₁ : IsPSD C₁ := isPSD_add (Aint_psd ha hc ha1) (Aint_psd ha hc hb1)
  have hC₂ : IsPSD C₂ := isPSD_add (Aint_psd ha hc ha2) (Aint_psd ha hc hb2)
  have e₁ : Aint a₀ t₁ s₁ - v' • (1 : E →L[ℝ] E) = B₀ + C₁ := by
    rw [← Aint_add ha t₁ a s₁, ← Aint_add ha a b s₁]; simp only [B₀, C₁]; abel
  have e₂ : Aint a₀ t₂ s₂ - v' • (1 : E →L[ℝ] E) = B₀ + C₂ := by
    rw [← Aint_add ha t₂ a s₂, ← Aint_add ha a b s₂]; simp only [B₀, C₂]; abel
  have n₁ : ‖C₁‖ ≤ M * (|t₁ - t₂| + |s₁ - s₂|) := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (Aint_norm ha ha1) (Aint_norm ha hb1)).trans ?_
    rw [← mul_add]; gcongr
    · exact (norm_nonneg _).trans (ha.2.2.2 0)
    · exact kmax t₁ t₂
    · exact kmin s₁ s₂
  have n₂ : ‖C₂‖ ≤ M * (|t₁ - t₂| + |s₁ - s₂|) := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (Aint_norm ha ha2) (Aint_norm ha hb2)).trans ?_
    rw [← mul_add]; gcongr
    · exact (norm_nonneg _).trans (ha.2.2.2 0)
    · simp only [a]; rw [max_comm, abs_sub_comm]; exact kmax t₂ t₁
    · simp only [b]; rw [min_comm, abs_sub_comm]; exact kmin s₂ s₁
  rw [e₁, e₂]
  have k1 := (Pg_incr hB₀ hC₁ hcψ hS hL0 hL x₁).trans
    (by gcongr : L * (Real.sqrt ‖C₁‖ * mom d 1) ≤
      L * (Real.sqrt (M * (|t₁ - t₂| + |s₁ - s₂|)) * mom d 1))
  have k4 := (Pg_incr hB₀ hC₂ hcψ hS hL0 hL x₂).trans
    (by gcongr : L * (Real.sqrt ‖C₂‖ * mom d 1) ≤
      L * (Real.sqrt (M * (|t₁ - t₂| + |s₁ - s₂|)) * mom d 1))
  have k3 := Pg_lip hcψ hS hL B₀ x₁ x₂
  rw [norm_sub_rev] at k4
  calc ‖Pg (B₀ + C₁) ψ x₁ - Pg (B₀ + C₂) ψ x₂‖
      = ‖(Pg (B₀ + C₁) ψ x₁ - Pg B₀ ψ x₁) + (Pg B₀ ψ x₁ - Pg B₀ ψ x₂) +
          (Pg B₀ ψ x₂ - Pg (B₀ + C₂) ψ x₂)‖ := by congr 1; abel
    _ ≤ ‖Pg (B₀ + C₁) ψ x₁ - Pg B₀ ψ x₁‖ + ‖Pg B₀ ψ x₁ - Pg B₀ ψ x₂‖ +
          ‖Pg B₀ ψ x₂ - Pg (B₀ + C₂) ψ x₂‖ := norm_add₃_le
    _ ≤ _ := by linarith
lemma kern_contAt (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {p₀ : ℝ × ℝ × E} (hp₀ : p₀.1 < p₀.2.1) :
    ContinuousAt (fun p : ℝ × ℝ × E => kern a₀ c e e' p.1 p.2.1 p.2.2) p₀ := by
  obtain ⟨t₀, s₀, u₀⟩ := p₀
  simp only at hp₀
  set sg₀ := s₀ - t₀
  have hsg : 0 < sg₀ := sub_pos.2 hp₀
  set v' := c * sg₀ / 4
  have hv' : 0 < v' := by positivity
  obtain ⟨L, hL0, hL⟩ := g2_lip (d := d) hv' he he'
  obtain ⟨S, hS⟩ := g2_norm_bdd (d := d) hv' he he'
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  set om : ℝ × ℝ × E → ℝ := fun p => 2 * (L * (Real.sqrt (M * (|p.1 - t₀| + |p.2.1 - s₀|)) *
    mom d 1)) + L * ‖p.2.2 - u₀‖
  have homc : Continuous om := by fun_prop
  have hom0 : om (t₀, s₀, u₀) = 0 := by simp [om]
  have hN : {p : ℝ × ℝ × E | |p.1 - t₀| < sg₀ / 4 ∧ |p.2.1 - s₀| < sg₀ / 4} ∈
      nhds (t₀, s₀, u₀) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × E => |p.1 - t₀|)
        continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × E => |p.2.1 - s₀|) continuous_const)
    · simp only [Set.mem_setOf_eq, sub_self, abs_zero]; constructor <;> linarith
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by have := homc.tendsto (t₀, s₀, u₀); rwa [hom0] at this)
  filter_upwards [hN] with p hp
  obtain ⟨t, s, u⟩ := p
  simp only [Set.mem_setOf_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_lt] at h1 h2
  have hts : t < s := by linarith
  have hmm : max t t₀ ≤ min s s₀ := max_le (le_min (by linarith) (by linarith))
    (le_min (by linarith) (by linarith))
  have hvm : v' ≤ c * (min s s₀ - max t t₀) := by
    have : sg₀ / 4 ≤ min s s₀ - max t t₀ := by
      have a1 : max t t₀ ≤ t₀ + sg₀ / 4 := max_le (by linarith) (by linarith)
      have a2 : s₀ - sg₀ / 4 ≤ min s s₀ := le_min (by linarith) (by linarith)
      simp only [sg₀] at *; linarith
    simp only [v']
    nlinarith
  rw [kern_eq ha hc he he' hts hv' (by simp only [v', sg₀]; nlinarith),
    kern_eq ha hc he he' hp₀ hv' (by simp only [v', sg₀]; nlinarith)]
  exact Pg_close_v ha hc.le hmm hvm (g2_cont v' e e') hS hL0 hL u u₀
lemma kern_contOn (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ × E => kern a₀ c e e' p.1 p.2.1 p.2.2) {p | p.1 < p.2.1} :=
  fun p hp => (kern_contAt ha hc he he' hp).continuousWithinAt
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma lint_Pg_le (B : E →L[ℝ] E) {g : E → ℝ} (hg : Continuous g) (ρ : E → ℝ≥0∞)
    (hρ : Measurable ρ) :
    ∫⁻ u, ρ u * ‖Pg B g u‖ₑ ≤ ∫⁻ w, (∫⁻ u, ρ (u - w) * ‖g u‖ₑ) ∂gm B := by
  calc ∫⁻ u, ρ u * ‖Pg B g u‖ₑ ≤ ∫⁻ u, ∫⁻ w, ρ u * ‖g (u + w)‖ₑ ∂gm B := by
        refine lintegral_mono fun u => ?_
        have hm : Measurable fun w : E => ‖g (u + w)‖ₑ :=
          (hg.comp (by fun_prop : Continuous fun w : E => u + w)).measurable.enorm
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
    _ = ∫⁻ w, (∫⁻ u, ρ u * ‖g (u + w)‖ₑ) ∂gm B := by
        refine lintegral_lintegral_swap ?_
        exact ((hρ.comp measurable_fst).mul
          (by fun_prop : Continuous fun z : E × E => g (z.1 + z.2)).measurable.enorm).aemeasurable
    _ = _ := by
        congr 1; funext w
        rw [← lintegral_add_right_eq_self (μ := volume) (fun u => ρ (u - w) * ‖g u‖ₑ) w]
        simp
lemma lint_Pg_shift (B : E →L[ℝ] E) {g : E → ℝ} (hg : Continuous g) {S : ℝ}
    (hS : ∀ y, ‖g y‖ ≤ S) (δ : E) :
    ∫⁻ u, ‖Pg B g (u + δ) - Pg B g u‖ₑ ≤ ∫⁻ u, ‖g (u + δ) - g u‖ₑ := by
  calc ∫⁻ u, ‖Pg B g (u + δ) - Pg B g u‖ₑ ≤ ∫⁻ u, ∫⁻ w, ‖g (u + w + δ) - g (u + w)‖ₑ ∂gm B := by
        refine lintegral_mono fun u => ?_
        simp only [Pg]
        rw [← integral_sub (integrable_Pg hg hS B _) (integrable_Pg hg hS B _)]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        congr 1; funext w; congr 2; abel
    _ = ∫⁻ w, (∫⁻ u, ‖g (u + w + δ) - g (u + w)‖ₑ) ∂gm B := by
        refine lintegral_lintegral_swap ?_
        exact (by fun_prop : Continuous fun z : E × E => g (z.1 + z.2 + δ) - g (z.1 + z.2)
          ).measurable.enorm.aemeasurable
    _ = ∫⁻ w, (∫⁻ u, ‖g (u + δ) - g u‖ₑ) ∂gm B := by
        congr 1; funext w
        rw [← lintegral_add_right_eq_self (μ := volume) (fun u => ‖g (u + δ) - g u‖ₑ) w]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
lemma lint_Pg_sub_self (B : E →L[ℝ] E) {g : E → ℝ} (hg : Continuous g) {S : ℝ}
    (hS : ∀ y, ‖g y‖ ≤ S) :
    ∫⁻ u, ‖Pg B g u - g u‖ₑ ≤ ∫⁻ w, (∫⁻ u, ‖g (u + w) - g u‖ₑ) ∂gm B := by
  calc ∫⁻ u, ‖Pg B g u - g u‖ₑ ≤ ∫⁻ u, ∫⁻ w, ‖g (u + w) - g u‖ₑ ∂gm B := by
        refine lintegral_mono fun u => ?_
        have : Pg B g u - g u = ∫ w, (g (u + w) - g u) ∂gm B := by
          rw [integral_sub (integrable_Pg hg hS B _) (integrable_const _), integral_const]
          simp [Pg]
        rw [this]
        exact enorm_integral_le_lintegral_enorm _
    _ = _ := by
        refine lintegral_lintegral_swap ?_
        exact (by fun_prop : Continuous fun z : E × E => g (z.1 + z.2) - g z.1
          ).measurable.enorm.aemeasurable
lemma lint_shift_of_deriv {g : E → ℝ} {G : E → ℝ} (hgd : ∀ y, HasFDerivAt g (fderiv ℝ g y) y)
    (hgc : Continuous fun y => fderiv ℝ g y) (hGc : Continuous G) (hGi : Integrable G)
    (hG : ∀ y, ‖fderiv ℝ g y‖ ≤ G y) (δ : E) :
    ∫⁻ u, ‖g (u + δ) - g u‖ₑ ≤ ENNReal.ofReal (‖δ‖ * ∫ u, G u) := by
  have hG0 : ∀ y, 0 ≤ G y := fun y => (norm_nonneg _).trans (hG y)
  have step : ∀ u, ‖g (u + δ) - g u‖ₑ ≤
      ∫⁻ θ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (G (u + θ • δ) * ‖δ‖) := by
    intro u
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => g (u + θ • δ)) (fderiv ℝ g (u + θ • δ) δ) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => u + θ • δ) δ θ := by
        simpa using ((hasDerivAt_id θ).smul_const δ).const_add u
      exact (hgd (u + θ • δ)).comp_hasDerivAt θ h1
    have hint : IntervalIntegrable (fun θ : ℝ => fderiv ℝ g (u + θ • δ) δ) volume 0 1 :=
      (by fun_prop : Continuous fun θ : ℝ => fderiv ℝ g (u + θ • δ) δ).intervalIntegrable _ _
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hint
    simp only [zero_smul, add_zero, one_smul] at e
    rw [← e, intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun θ => ?_)
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)))
  calc ∫⁻ u, ‖g (u + δ) - g u‖ₑ
      ≤ ∫⁻ u, ∫⁻ θ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (G (u + θ • δ) * ‖δ‖) :=
        lintegral_mono step
    _ = ∫⁻ θ in Set.Ioc (0:ℝ) 1, ∫⁻ u, ENNReal.ofReal (G (u + θ • δ) * ‖δ‖) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.measurable_ofReal.comp ((by fun_prop :
          Continuous fun z : E × ℝ => G (z.1 + z.2 • δ) * ‖δ‖).measurable)).aemeasurable
    _ = ∫⁻ θ in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (‖δ‖ * ∫ u, G u) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        rw [lintegral_add_right_eq_self (μ := volume) (fun u => ENNReal.ofReal (G u * ‖δ‖)),
          ← ofReal_integral_eq_lintegral_ofReal (hGi.mul_const _)
            (Filter.Eventually.of_forall fun u => mul_nonneg (hG0 u) (norm_nonneg _)),
          integral_mul_const, mul_comm]
    _ = _ := by simp
lemma mom_zero : mom d 0 = 1 := by simp [mom]
lemma integrable_gv_mul_pow' {v : ℝ} (hv : 0 < v) (k : ℕ) (a : ℝ) :
    Integrable (fun u : E => gv d v u * (‖u‖ ^ k * a)) := by
  simpa [mul_assoc] using (integrable_gv_pow (d := d) hv k).mul_const a
lemma integral_gv_pow_mul {v : ℝ} (hv : 0 < v) (k : ℕ) (a : ℝ) :
    ∫ u : E, gv d v u * (‖u‖ ^ k * a) = Real.sqrt v ^ k * mom d k * a := by
  rw [← moment_gv hv k, ← integral_mul_const]; congr 1; funext u; ring
lemma lint_g2 {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ∫⁻ u, ‖g2 d v e e' u‖ₑ ≤ ENNReal.ofReal ((mom d 2 + 1) / v) := by
  have hi : Integrable (fun u : E => gv d v u * (‖u‖ ^ 2 * (1 / v ^ 2)) +
      gv d v u * (‖u‖ ^ 0 * (1 / v))) :=
    (integrable_gv_mul_pow' hv 2 _).add (integrable_gv_mul_pow' hv 0 _)
  calc ∫⁻ u, ‖g2 d v e e' u‖ₑ ≤ ∫⁻ u, ENNReal.ofReal (gv d v u * (‖u‖ ^ 2 * (1 / v ^ 2)) +
        gv d v u * (‖u‖ ^ 0 * (1 / v))) := by
        refine lintegral_mono fun u => ?_
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ((abs_g2_le hv he he' u).trans (le_of_eq ?_))
        ring
    _ = ENNReal.ofReal ((mom d 2 + 1) / v) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => by
          have := (gv_pos hv u).le; positivity), integral_add (integrable_gv_mul_pow' hv 2 _)
          (integrable_gv_mul_pow' hv 0 _), integral_gv_pow_mul hv, integral_gv_pow_mul hv,
          mom_zero]
        congr 1
        rw [Real.sq_sqrt hv.le]; field_simp
lemma lint_g2_mom2 {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ ≤ ENNReal.ofReal (mom d 4 + mom d 2) := by
  have hi : Integrable (fun u : E => gv d v u * (‖u‖ ^ 4 * (1 / v ^ 2)) +
      gv d v u * (‖u‖ ^ 2 * (1 / v))) :=
    (integrable_gv_mul_pow' hv 4 _).add (integrable_gv_mul_pow' hv 2 _)
  calc ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ
      ≤ ∫⁻ u, ENNReal.ofReal (gv d v u * (‖u‖ ^ 4 * (1 / v ^ 2)) +
        gv d v u * (‖u‖ ^ 2 * (1 / v))) := by
        refine lintegral_mono fun u => ?_
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (abs_g2_le hv he he' u)
          (by positivity)).trans (le_of_eq ?_))
        ring
    _ = ENNReal.ofReal (mom d 4 + mom d 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => by
          have := (gv_pos hv u).le; positivity), integral_add (integrable_gv_mul_pow' hv 4 _)
          (integrable_gv_mul_pow' hv 2 _), integral_gv_pow_mul hv, integral_gv_pow_mul hv]
        congr 1
        have h4 : Real.sqrt v ^ 4 = v ^ 2 := by
          rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
        rw [h4, Real.sq_sqrt hv.le]; field_simp
lemma lint_g2_shift {v : ℝ} (hv : 0 < v) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) (δ : E) :
    ∫⁻ u, ‖g2 d v e e' (u + δ) - g2 d v e e' u‖ₑ ≤
      ENNReal.ofReal (‖δ‖ * ((mom d 3 + 3 * mom d 1) / Real.sqrt v ^ 3)) := by
  have hi : Integrable (fun u : E => gv d v u * (‖u‖ ^ 3 * (1 / v ^ 3)) +
      gv d v u * (‖u‖ ^ 1 * (3 / v ^ 2))) :=
    (integrable_gv_mul_pow' hv 3 _).add (integrable_gv_mul_pow' hv 1 _)
  have h := lint_shift_of_deriv (g := g2 d v e e') (G := fun u => gv d v u * (‖u‖ ^ 3 * (1 / v ^ 3)) +
      gv d v u * (‖u‖ ^ 1 * (3 / v ^ 2)))
    (fun y => ((hasFDerivAt_g2 hv e e' y).differentiableAt).hasFDerivAt)
    (by
      have : (fun y => fderiv ℝ (g2 d v e e') y) = fun u =>
          gv d v u • ((1 / v ^ 2) • (⟪u, e⟫ • innerSL ℝ e' + ⟪u, e'⟫ • innerSL ℝ e)) +
          (⟪u, e⟫ * ⟪u, e'⟫ / v ^ 2 - ⟪e, e'⟫ / v) • (-(gv d v u / v) • innerSL ℝ u) :=
        funext fun u => (hasFDerivAt_g2 hv e e' u).fderiv
      rw [this]; have := gv_cont (d := d) v; fun_prop)
    (by have := gv_cont (d := d) v; fun_prop) hi
    (fun y => (norm_fderiv_g2_le hv he he' y).trans (le_of_eq (by ring))) δ
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [integral_add (integrable_gv_mul_pow' hv 3 _) (integrable_gv_mul_pow' hv 1 _),
    integral_gv_pow_mul hv, integral_gv_pow_mul hv]
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hv2 : v = Real.sqrt v ^ 2 := (Real.sq_sqrt hv.le).symm
  rw [hv2]
  simp only [Real.sqrt_sq hs.le]
  field_simp
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma kern_def_psd (ha : GoodCoef c M a₀) (hc : 0 < c) {t s : ℝ} (hts : t < s) :
    IsPSD (Aint a₀ t s - (c * (s - t) / 2) • (1 : E →L[ℝ] E)) :=
  Aint_sub_psd ha hc.le hts.le (by nlinarith [sub_pos.2 hts])
lemma kern_bdd (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) :
    Continuous (kern a₀ c e e' t s) ∧ ∃ S, ∀ u, ‖kern a₀ c e e' t s u‖ ≤ S := by
  have hv : 0 < c * (s - t) / 2 := by nlinarith [sub_pos.2 hts]
  obtain ⟨S, hS⟩ := g2_norm_bdd (d := d) hv he he'
  exact ⟨continuous_Pg (g2_cont _ e e') hS _, S, Pg_norm_le hS _⟩
lemma kern_L1 (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) :
    ∫⁻ u, ‖kern a₀ c e e' t s u‖ₑ ≤ ENNReal.ofReal (2 * (mom d 2 + 1) / (c * (s - t))) := by
  have hv : 0 < c * (s - t) / 2 := by nlinarith [sub_pos.2 hts]
  have h := lint_Pg_le (Aint a₀ t s - (c * (s - t) / 2) • (1 : E →L[ℝ] E))
    (g2_cont (d := d) (c * (s - t) / 2) e e') (fun _ => 1) measurable_const
  simp only [one_mul] at h
  refine h.trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  refine (lint_g2 hv he he').trans (le_of_eq ?_)
  congr 1; field_simp
lemma norm_kern_cov_le (ha : GoodCoef c M a₀) {t s : ℝ} (hts : t ≤ s) (v : ℝ) (hv : 0 ≤ v) :
    ‖Aint a₀ t s - v • (1 : E →L[ℝ] E)‖ ≤ M * (s - t) + v := by
  refine (norm_sub_le _ _).trans (add_le_add (Aint_norm ha hts) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
  exact mul_le_of_le_one_right hv (ContinuousLinearMap.norm_id_le)
lemma kern_mom2 (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) :
    ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖kern a₀ c e e' t s u‖ₑ ≤
      ENNReal.ofReal (2 * (mom d 4 + mom d 2) + 2 * (mom d 2 * (mom d 2 + 1)) * (2 * M / c + 1)) := by
  set v := c * (s - t) / 2 with hvdef
  have hsg : 0 < s - t := sub_pos.2 hts
  have hv : 0 < v := by positivity
  set B := Aint a₀ t s - v • (1 : E →L[ℝ] E)
  have hB : IsPSD B := kern_def_psd ha hc hts
  have hm2 : 0 ≤ mom d 2 := mom_nonneg 2
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  have h := lint_Pg_le B (g2_cont (d := d) v e e') (fun u => ENNReal.ofReal (‖u‖ ^ 2))
    (by fun_prop)
  refine h.trans ?_
  have hgm : Measurable fun u => ‖g2 d v e e' u‖ₑ := (g2_cont (d := d) v e e').measurable.enorm
  have hum : Measurable fun u : E => ENNReal.ofReal (‖u‖ ^ 2) := by fun_prop
  set X := ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ
  set Y := ∫⁻ u, ‖g2 d v e e' u‖ₑ
  have key : ∀ w : E, ∫⁻ u, ENNReal.ofReal (‖u - w‖ ^ 2) * ‖g2 d v e e' u‖ₑ ≤
      2 * X + 2 * ENNReal.ofReal (‖w‖ ^ 2) * Y := by
    intro w
    calc ∫⁻ u, ENNReal.ofReal (‖u - w‖ ^ 2) * ‖g2 d v e e' u‖ₑ
        ≤ ∫⁻ u, (2 * (ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ) +
          2 * ENNReal.ofReal (‖w‖ ^ 2) * ‖g2 d v e e' u‖ₑ) := by
          refine lintegral_mono fun u => ?_
          have : ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
            have h1 := norm_sub_le u w
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [norm_nonneg u, norm_nonneg w, sq_nonneg (‖u‖ - ‖w‖)]
          calc ENNReal.ofReal (‖u - w‖ ^ 2) * ‖g2 d v e e' u‖ₑ
              ≤ ENNReal.ofReal (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) * ‖g2 d v e e' u‖ₑ := by
                gcongr
            _ = _ := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
                simp only [ENNReal.ofReal_ofNat]
                ring
      _ = 2 * X + 2 * ENNReal.ofReal (‖w‖ ^ 2) * Y := by
          have hm2 : Measurable fun u : E => ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ :=
            hum.mul hgm
          have hm1 : Measurable fun u : E => 2 * (ENNReal.ofReal (‖u‖ ^ 2) * ‖g2 d v e e' u‖ₑ) :=
            hm2.const_mul 2
          rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, lintegral_const_mul _ hgm]
  refine (lintegral_mono key).trans ?_
  have hw2 : ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) ∂gm B ≤ ENNReal.ofReal ((M * (s - t) + v) * mom d 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_pow_gm B 2)
      (Filter.Eventually.of_forall fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ((moment_gm_le hB 2).trans ?_)
    rw [Real.sq_sqrt (norm_nonneg _)]
    gcongr
    exact norm_kern_cov_le ha hts.le v hv.le
  have hm3 : Measurable fun w : E => 2 * ENNReal.ofReal (‖w‖ ^ 2) := hum.const_mul 2
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_mul_const _ hm3, lintegral_const_mul _ hum]
  have e1 : X ≤ ENNReal.ofReal (mom d 4 + mom d 2) := lint_g2_mom2 hv he he'
  have e2 : Y ≤ ENNReal.ofReal ((mom d 2 + 1) / v) := lint_g2 hv he he'
  calc 2 * X + 2 * (∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) ∂gm B) * Y
      ≤ 2 * ENNReal.ofReal (mom d 4 + mom d 2) +
        2 * ENNReal.ofReal ((M * (s - t) + v) * mom d 2) * ENNReal.ofReal ((mom d 2 + 1) / v) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg (by nlinarith) hm2)),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg (mom_nonneg 4) hm2))
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by nlinarith) hm2))
              (div_nonneg (by linarith) hv.le))]
        congr 1
        simp only [hvdef]
        field_simp
lemma kern_shift (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) (δ : E) :
    ∫⁻ u, ‖kern a₀ c e e' t s (u + δ) - kern a₀ c e e' t s u‖ₑ ≤
      ENNReal.ofReal (‖δ‖ * ((mom d 3 + 3 * mom d 1) / Real.sqrt (c * (s - t) / 2) ^ 3)) := by
  have hv : 0 < c * (s - t) / 2 := by nlinarith [sub_pos.2 hts]
  obtain ⟨S, hS⟩ := g2_norm_bdd (d := d) hv he he'
  exact (lint_Pg_shift _ (g2_cont _ e e') hS δ).trans (lint_g2_shift hv he he' δ)
lemma kern_semi_t (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t t' s : ℝ} (htt : t ≤ t') (hts : t' < s) :
    kern a₀ c e e' t s = Pg (Aint a₀ t t') (kern a₀ c e e' t' s) := by
  have hv : 0 < c * (s - t') / 2 := by nlinarith [sub_pos.2 hts]
  obtain ⟨S, hS⟩ := g2_norm_bdd (d := d) hv he he'
  rw [kern_eq ha hc he he' (lt_of_le_of_lt htt hts) hv (by nlinarith)]
  funext u
  unfold kern
  rw [← Pg_add (Aint_psd ha hc.le htt) (kern_def_psd ha hc hts) (g2_cont _ e e') hS]
  congr 1
  rw [← Aint_add ha t t' s]; abel
lemma kern_semi_s (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s' s : ℝ} (hts : t < s') (hss : s' ≤ s) :
    kern a₀ c e e' t s = Pg (Aint a₀ s' s) (kern a₀ c e e' t s') := by
  have hv : 0 < c * (s' - t) / 2 := by nlinarith [sub_pos.2 hts]
  obtain ⟨S, hS⟩ := g2_norm_bdd (d := d) hv he he'
  rw [kern_eq ha hc he he' (lt_of_lt_of_le hts hss) hv (by nlinarith)]
  funext u
  unfold kern
  rw [← Pg_add (Aint_psd ha hc.le hss) (kern_def_psd ha hc hts) (g2_cont _ e e') hS]
  congr 1
  rw [← Aint_add ha t s' s]; abel
lemma kern_smooth_L1 (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) {C : E →L[ℝ] E} (hC : IsPSD C) :
    ∫⁻ u, ‖Pg C (kern a₀ c e e' t s) u - kern a₀ c e e' t s u‖ₑ ≤
      ENNReal.ofReal (Real.sqrt ‖C‖ * mom d 1 *
        ((mom d 3 + 3 * mom d 1) / Real.sqrt (c * (s - t) / 2) ^ 3)) := by
  obtain ⟨hk, S, hS⟩ := kern_bdd ha hc he he' (c := c) (M := M) (a₀ := a₀) (d := d) hts
  refine (lint_Pg_sub_self C hk hS).trans ?_
  set K := (mom d 3 + 3 * mom d 1) / Real.sqrt (c * (s - t) / 2) ^ 3
  have hK : 0 ≤ K := div_nonneg (add_nonneg (mom_nonneg 3) (by linarith [mom_nonneg (d := d) 1]))
    (by positivity)
  calc ∫⁻ w, (∫⁻ u, ‖kern a₀ c e e' t s (u + w) - kern a₀ c e e' t s u‖ₑ) ∂gm C
      ≤ ∫⁻ w, ENNReal.ofReal (‖w‖ * K) ∂gm C :=
        lintegral_mono fun w => kern_shift ha hc he he' hts w
    _ = ENNReal.ofReal ((∫ w, ‖w‖ ∂gm C) * K) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (by simpa using (integrable_norm_pow_gm C 1).mul_const K)
          (Filter.Eventually.of_forall fun w => by positivity), integral_mul_const]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK)
        simpa using moment_gm_le hC 1
lemma Pg_D2_apply (B : E →L[ℝ] E) {χ : E → ℝ} (h1 : Differentiable ℝ χ)
    (h2 : Differentiable ℝ (fderiv ℝ χ)) (h3 : Continuous (fderiv ℝ (fderiv ℝ χ)))
    {S S₁ S₂ : ℝ} (hS : ∀ y, ‖χ y‖ ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ χ y‖ ≤ S₁)
    (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ S₂) (e e' y : E) :
    fderiv ℝ (fderiv ℝ (Pg B χ)) y e e' = Pg B (fun y => fderiv ℝ (fderiv ℝ χ) y e e') y := by
  obtain ⟨-, -, -, p4⟩ := Pg_D2 B h1 h2 h3 hS hS₁ hS₂
  rw [p4]
  have i1 := integrable_Pg (F := E →L[ℝ] E →L[ℝ] ℝ) h3 hS₂ B y
  simp only [Pg]
  rw [ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply
    (i1.apply_continuousLinearMap e)]
lemma kern_repr (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1)
    (he' : ‖e'‖ ≤ 1) {t s : ℝ} (hts : t < s) {φ : E → ℝ} (d1 : Differentiable ℝ φ)
    (d2 : Differentiable ℝ (fderiv ℝ φ)) (c2 : Continuous (fderiv ℝ (fderiv ℝ φ)))
    {S S₁ S₂ : ℝ} (hS : ∀ y, ‖φ y‖ ≤ S) (hS₁ : ∀ y, ‖fderiv ℝ φ y‖ ≤ S₁)
    (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ S₂) (hφi : Integrable φ) (x : E) :
    ∫ u, kern a₀ c e e' t s u * φ (x + u) =
      Pg (Aint a₀ t s) (fun y => fderiv ℝ (fderiv ℝ φ) y e e') x := by
  set v := c * (s - t) / 2
  have hv : 0 < v := div_pos (mul_pos hc (sub_pos.2 hts)) two_pos
  set B := Aint a₀ t s - v • (1 : E →L[ℝ] E)
  have hB : IsPSD B := kern_def_psd ha hc hts
  obtain ⟨S', hS'⟩ := g2_norm_bdd (d := d) hv he he'
  have hφx : Integrable fun u => φ (x + u) := hφi.comp_add_left x
  have e1 : ∫ u, kern a₀ c e e' t s u * φ (x + u) =
      ∫ u, g2 d v e e' u * Pg B φ (x + u) := by
    have hφxc : Continuous fun u => φ (x + u) := d1.continuous.comp (by fun_prop)
    have := integral_mul_Pg_comm hB (g2_cont v e e') hφxc
      (integrable_g2 hv he he') hφx hS' (fun y => hS (x + y))
    simp only [kern]
    rw [funext fun u => mul_comm (Pg B (g2 d v e e') u) (φ (x + u)), ← this]
    congr 1; funext u; congr 1; simp only [Pg]; congr 1; funext w; rw [add_assoc]
  obtain ⟨p1, p2, p3, p4⟩ := Pg_D2 B d1 d2 c2 hS hS₁ hS₂
  have hp3c : Continuous (fderiv ℝ (fderiv ℝ (Pg B φ))) := by rw [p4]; exact continuous_Pg c2 hS₂ B
  have ib := ibp_g2' hv he he' p1 p3 hp3c (S := S) (S₁ := S₁) (S₂ := S₂)
    (fun y => by rw [← Real.norm_eq_abs]; exact Pg_norm_le hS B y)
    (fun y => by rw [p2]; exact Pg_norm_le hS₁ B y)
    (fun y => by rw [p4]; exact Pg_norm_le hS₂ B y) x
  have hψc : Continuous fun y => fderiv ℝ (fderiv ℝ φ) y e e' :=
    (c2.clm_apply continuous_const).clm_apply continuous_const
  have hψb : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y e e'‖ ≤ S₂ * ‖e‖ * ‖e'‖ := fun y => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hS₂ y)
  rw [e1, ← ib]
  simp_rw [Pg_D2_apply B d1 d2 c2 hS hS₁ hS₂ e e']
  have hsplit : Aint a₀ t s = v • (1 : E →L[ℝ] E) + B := by simp only [B]; abel
  rw [hsplit, Pg_add (isPSD_smul_one hv.le) hB hψc hψb]
  conv_rhs => rw [Pg, integral_gm_smul_one hv]
  simp only [smul_eq_mul]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma lint_exp_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ τ in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-lam * τ)) = ENNReal.ofReal (1 / lam) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (exp_neg_integrableOn_Ioi 0 hlam)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rw [integral_exp_mul_Ioi (by linarith : -lam < 0) 0]
  congr 1; simp
lemma lint_exp_le0 {lam : ℝ} (hlam : 0 < lam) (η : ℝ) (hη : 0 ≤ η) :
    ∫⁻ τ, ENNReal.ofReal (if η < τ then Real.exp (-lam * τ) else 0) ≤ ENNReal.ofReal (1 / lam) := by
  rw [← lint_exp_Ioi hlam, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun τ => ?_
  by_cases h : η < τ
  · rw [if_pos h, Set.indicator_of_mem (show τ ∈ Set.Ioi (0:ℝ) from lt_of_le_of_lt hη h)]
  · rw [if_neg h]; simp
lemma lint_exp_le {lam : ℝ} (hlam : 0 < lam) (t η : ℝ) (hη : 0 ≤ η) :
    ∫⁻ s, ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) ≤
      ENNReal.ofReal (1 / lam) := by
  rw [lintegral_sub_right_eq_self (μ := volume)
    (fun τ => ENNReal.ofReal (if η < τ then Real.exp (-lam * τ) else 0)) t]
  exact lint_exp_le0 hlam η hη
lemma lint_exp_le' {lam : ℝ} (hlam : 0 < lam) (s η : ℝ) (hη : 0 ≤ η) :
    ∫⁻ t, ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) ≤
      ENNReal.ofReal (1 / lam) := by
  rw [lintegral_sub_left_eq_self (μ := volume)
    (fun τ => ENNReal.ofReal (if η < τ then Real.exp (-lam * τ) else 0)) s]
  exact lint_exp_le0 hlam η hη
noncomputable def Kη (a₀ : ℝ → E →L[ℝ] E) (c lam η : ℝ) (e e' : E) (z w : ℝ × E) : ℝ :=
  if η < w.1 - z.1 then Real.exp (-lam * (w.1 - z.1)) * kern a₀ c e e' z.1 w.1 (w.2 - z.2) else 0
lemma Kη_meas (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    (lam : ℝ) {η : ℝ} (hη : 0 ≤ η) : Measurable (Function.uncurry (Kη a₀ c lam η e e')) := by
  classical
  set S : Set ((ℝ × E) × (ℝ × E)) := {p | η < p.2.1 - p.1.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  set f : (ℝ × E) × (ℝ × E) → ℝ := fun p =>
    Real.exp (-lam * (p.2.1 - p.1.1)) * kern a₀ c e e' p.1.1 p.2.1 (p.2.2 - p.1.2)
  have hf : ContinuousOn f S := by
    refine ((by fun_prop : Continuous fun p : (ℝ × E) × (ℝ × E) =>
      Real.exp (-lam * (p.2.1 - p.1.1))).continuousOn).mul ?_
    refine (kern_contOn ha hc he he').comp (f := fun p : (ℝ × E) × (ℝ × E) =>
      (p.1.1, p.2.1, p.2.2 - p.1.2)) (by fun_prop : Continuous _).continuousOn ?_
    intro p hp
    simp only [S, Set.mem_setOf_eq] at hp
    show p.1.1 < p.2.1
    linarith
  have e : Function.uncurry (Kη a₀ c lam η e e') = S.piecewise f (fun _ => 0) := by
    funext p
    simp only [Function.uncurry, Kη, Set.piecewise, S, Set.mem_setOf_eq, f]
  rw [e]
  exact hf.measurable_piecewise continuousOn_const hS
lemma Kη_slice_le (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    (lam : ℝ) {η : ℝ} (hη : 0 < η) (t s : ℝ) (F : E → E)
    (hF : ∫⁻ y, ‖kern a₀ c e e' t s (F y)‖ₑ = ∫⁻ u, ‖kern a₀ c e e' t s u‖ₑ) :
    ∫⁻ y, ‖(if η < s - t then Real.exp (-lam * (s - t)) * kern a₀ c e e' t s (F y) else 0)‖ₑ ≤
      ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) := by
  have hm : 0 ≤ mom d 2 + 1 := by linarith [mom_nonneg (d := d) 2]
  by_cases h : η < s - t
  · simp only [if_pos h, enorm_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF]
    gcongr
    refine (kern_L1 ha hc he he' (by linarith : t < s)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · simp [if_neg h]
lemma Kη_row (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) (z : ℝ × E) :
    ∫⁻ w, ‖Kη a₀ c lam η e e' z w‖ₑ ≤
      ENNReal.ofReal (1 / lam) * ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) := by
  have hm : Measurable fun w => ‖Kη a₀ c lam η e e' z w‖ₑ :=
    ((Kη_meas ha hc he he' lam hη.le).comp (measurable_const.prodMk measurable_id)).enorm
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ s, ∫⁻ y, ‖Kη a₀ c lam η e e' z (s, y)‖ₑ
      ≤ ∫⁻ s, ENNReal.ofReal (if η < s - z.1 then Real.exp (-lam * (s - z.1)) else 0) *
        ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) := by
        refine lintegral_mono fun s => ?_
        exact Kη_slice_le ha hc he he' lam hη z.1 s (fun y => y - z.2)
          (lintegral_sub_right_eq_self (fun u => ‖kern a₀ c e e' z.1 s u‖ₑ) z.2)
    _ ≤ _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lint_exp_le hlam z.1 η hη.le
lemma Kη_col (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) (w : ℝ × E) :
    ∫⁻ z, ‖Kη a₀ c lam η e e' z w‖ₑ ≤
      ENNReal.ofReal (1 / lam) * ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) := by
  have hm : Measurable fun z => ‖Kη a₀ c lam η e e' z w‖ₑ :=
    ((Kη_meas ha hc he he' lam hη.le).comp (measurable_id.prodMk measurable_const)).enorm
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ t, ∫⁻ x, ‖Kη a₀ c lam η e e' (t, x) w‖ₑ
      ≤ ∫⁻ t, ENNReal.ofReal (if η < w.1 - t then Real.exp (-lam * (w.1 - t)) else 0) *
        ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) := by
        refine lintegral_mono fun t => ?_
        exact Kη_slice_le ha hc he he' lam hη t w.1 (fun x => w.2 - x)
          (lintegral_sub_left_eq_self (fun u => ‖kern a₀ c e e' t w.1 u‖ₑ) w.2)
    _ ≤ _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lint_exp_le' hlam w.1 η hη.le
end EthierKurtz.AN
end


