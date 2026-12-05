-- Prove2me | Definitions.hex_31.hex_a2.Def_Helfgott_MellinA1
-- name    : Helfgott_MellinA1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T12:50:07.377302+00:00
-- url     : https://prove2.me/theorems/31a28bee-b856-5bc4-9af0-801f4e611211
-- title:
--   Mellin core MellinA1
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore

/- ===== TernaryGoldbach/Explicit/MellinRotate.lean ===== -/

/-!
# The Mellin transform of the twisted Gaussian `t² e^{-t²/2} e(δt)`, by rotating the ray

For `s = σ + iτ` with `σ > -2` and `δ ∈ ℝ`,
`G_δ(s) = ∫₀^∞ t^{s+1} e^{-t²/2} e^{2πiδt} dt`
is the Mellin transform of `η(t) e(δt)`, `η(t) = t² e^{-t²/2}` ([H, Ch. 8], `F_δ(s + 2)` there).
Substituting `t = r e^{iθ}` (`|θ| < π/4`) does not change the integral: the `θ`-derivative of the
integrand is `i ∂_r (r · integrand)`, whose integral over `r ∈ (0, ∞)` vanishes. The rotated
integrand has modulus `r^{σ+1} e^{-θτ} e^{-r² cos 2θ/2 - 2πδ r sin θ}`; completing the square and
choosing `θ` gives the bounds of [H, Cor 8.0.2] (`k = 2`) with the same exponents `0.1598` and
`0.1065` and smaller constants.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace TernaryGoldbach.Explicit

/-- The integrand of `G_δ(s)` after the substitution `t = r e^{iθ}`. -/
noncomputable def Jr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 1) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

/-- The `θ`-derivative of `Jr`. -/
noncomputable def Dr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) + 2 * π * I * δ * r * cexp (θ * I)))

/-- `r · Jr`, whose `r`-derivative is `Dr / i`. -/
noncomputable def Pr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 2) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

theorem re_exponent (δ θ r : ℝ) :
    (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I)).re =
      -r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ := by
  have h1 : cexp (2 * θ * I) = ((Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I := by
    rw [show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (θ * I) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I) =
      ((-r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ : ℝ) : ℂ) +
        ((-r ^ 2 * Real.sin (2 * θ) / 2 + 2 * π * δ * r * Real.cos θ : ℝ) : ℂ) * I := by
    rw [h1, h2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem norm_Jr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Jr s δ θ r‖ = r ^ (s.re + 1) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Jr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.one_re, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem norm_Pr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Pr s δ θ r‖ = r ^ (s.re + 2) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Pr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.re_ofNat, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `∂_θ Jr = Dr`. -/
theorem hasDerivAt_Jr_theta (s : ℂ) (δ r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Jr s δ θ r) (Dr s δ θ r) θ := by
  have hθ : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => cexp (θ * I * (s + 2)))
      (cexp (θ * I * (s + 2)) * (I * (s + 2))) θ := by
    have := ((hθ.mul_const I).mul_const (s + 2)).cexp
    convert this using 1; ring
  have h2 : HasDerivAt (fun θ : ℝ => cexp (2 * θ * I)) (cexp (2 * θ * I) * (2 * I)) θ := by
    have := ((hθ.const_mul 2).mul_const I).cexp
    convert this using 1; ring
  have h3 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) (cexp (θ * I) * I) θ := by
    have := (hθ.mul_const I).cexp
    convert this using 1; ring
  have hE : HasDerivAt (fun θ : ℝ => -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * r * cexp (θ * I))
      (-(r : ℂ) ^ 2 * (cexp (2 * θ * I) * (2 * I)) / 2 + 2 * π * I * δ * r * (cexp (θ * I) * I)) θ :=
    ((h2.const_mul (-(r : ℂ) ^ 2)).div_const 2).add (h3.const_mul (2 * π * I * δ * r))
  refine ((h1.const_mul ((r : ℂ) ^ (s + 1))).mul hE.cexp).congr_deriv ?_
  simp only [Dr, Jr]; ring

/-- `∂_r Pr = Dr / i` for `r > 0`. -/
theorem hasDerivAt_Pr_r (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => Pr s δ θ r) (-I * Dr s δ θ r) r := by
  have hr' : (r : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hr
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 2)) ((s + 2) * (r : ℂ) ^ (s + 2 - 1)) r :=
    ((hasDerivAt_id (r : ℂ)).cpow_const hr').comp_ofReal.congr_deriv (by simp)
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have hE : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * y * cexp (θ * I))
      (-(2 * (r : ℂ)) * cexp (2 * θ * I) / 2 + 2 * π * I * δ * cexp (θ * I)) r := by
    have h1 := ((hy.pow 2).neg.mul_const (cexp (2 * θ * I))).div_const 2
    have h2 := (hy.const_mul (2 * π * I * δ)).mul_const (cexp (θ * I))
    exact (h1.add h2).congr_deriv (by simp)
  refine ((hc.mul_const (cexp (θ * I * (s + 2)))).mul hE.cexp).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : (r : ℂ) ^ (s + 2 - 1) = (r : ℂ) ^ (s + 1) := by ring_nf
  have e2 : (r : ℂ) ^ (s + 2) = (r : ℂ) ^ (s + 1) * r := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.cpow_add _ _ hr0, Complex.cpow_one]
  rw [e1, e2]
  have hII : -I * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [Dr]
  rw [show -I * (Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)))) = Jr s δ θ r * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)) * (-I * I) by ring, hII, mul_one]
  simp only [Jr]
  ring

/-! ## Integrability and the vanishing of `∫ ∂_θ` -/

theorem exp_quad_le {a b r : ℝ} (ha : 0 < a) :
    Real.exp (-a * r ^ 2 + b * r) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
  have e : (a / 2) * (r - b / a) ^ 2 = a / 2 * r ^ 2 - b * r + b ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith

theorem integrableOn_rpow_mul_exp_quad {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) hp).const_mul
    (Real.exp (b ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg (le_of_lt hr) p; positivity)]
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

theorem tendsto_rpow_mul_exp_quad {p a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) atTop (𝓝 0) := by
  have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos ha) p).trans_tendsto
    (by
      have : Tendsto (fun x : ℝ => -(1 / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      exact Real.tendsto_exp_atBot.comp this)
  have h2 := h1.const_mul (Real.exp (b ^ 2 / (2 * a)))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have := Real.rpow_nonneg (le_of_lt hr) p; positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

/-- Uniform bound on the rotated integrand for `|θ| ≤ θ₁`. -/
theorem norm_Jr_le (s : ℂ) (δ : ℝ) {θ θ₁ r : ℝ} (hr : 0 < r) (hθ : |θ| ≤ θ₁) (hθ₁ : θ₁ ≤ π / 2) :
    ‖Jr s δ θ r‖ ≤ Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) := by
  rw [norm_Jr s δ θ hr]
  have hc : Real.cos (2 * θ₁) ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_abs (2 * θ), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have h1 : -θ * s.im ≤ θ₁ * |s.im| := by
    have := neg_abs_le (θ * s.im); rw [abs_mul] at this
    nlinarith [abs_nonneg s.im, abs_nonneg θ, neg_le_abs (θ * s.im)]
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * r := by
    have hs := Real.abs_sin_le_one θ
    have : |2 * π * δ * r * Real.sin θ| ≤ 2 * π * |δ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr]
      exact mul_le_of_le_one_right (by positivity) hs
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  have h3 : -(r ^ 2 * Real.cos (2 * θ) / 2) ≤ -(Real.cos (2 * θ₁) / 2) * r ^ 2 := by
    nlinarith [sq_nonneg r]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg hr.le _)

theorem continuousOn_Jr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Jr s δ θ) (Ioi 0) := by
  intro r hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold Jr
  have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) ^ (s + 1)) r :=
    Complex.continuousAt_ofReal_cpow_const r (s + 1) (Or.inr (ne_of_gt hr))
  exact (h1.mul continuousAt_const).mul (by fun_prop)

theorem continuousOn_Dr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Dr s δ θ) (Ioi 0) := by
  refine (continuousOn_Jr s δ θ).mul ?_
  exact Continuous.continuousOn (by fun_prop)

theorem integrableOn_Jr (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    IntegrableOn (Jr s δ θ) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  refine ((integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith)
    hc).const_mul (Real.exp (|θ| * |s.im|))).mono' ((continuousOn_Jr s δ θ).aestronglyMeasurable
    measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact norm_Jr_le s δ hr le_rfl (by linarith [Real.pi_pos])

theorem norm_Dr_le (s : ℂ) (δ θ r : ℝ) (hr : 0 < r) :
    ‖Dr s δ θ r‖ ≤ ‖Jr s δ θ r‖ * (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r) := by
  rw [Dr, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos Real.pi_pos]
    norm_num

theorem integrableOn_Dr_bound (s : ℂ) (δ : ℝ) {θ₁ : ℝ} (hθ₁ : θ₁ < π / 4) (hθ₀ : 0 ≤ θ₁)
    (hs : -2 < s.re) :
    IntegrableOn (fun r => Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r)) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * θ₁) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ₁) ⟨by linarith [Real.pi_pos], by linarith⟩
    positivity
  have i0 := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith) hc
  have i2 := integrableOn_rpow_mul_exp_quad (p := s.re + 3) (b := 2 * π * |δ|) (by linarith) hc
  have i1 := integrableOn_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) (by linarith) hc
  have i := ((i0.const_mul ‖s + 2‖).add (i2.add (i1.const_mul (2 * π * |δ|)))).const_mul
    (Real.exp (θ₁ * |s.im|))
  refine IntegrableOn.congr_fun (μ := volume) (s := Ioi (0:ℝ)) i (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  have e2 : r ^ (s.re + 3) = r ^ (s.re + 1) * r ^ 2 := by
    rw [show s.re + 3 = (s.re + 1) + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
    rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  simp only [Pi.add_apply]
  rw [e2, e1]; ring

/-- `∫₀^∞ ∂_θ Jr dr = 0`. -/
theorem integral_Dr_eq_zero (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    ∫ r in Ioi (0:ℝ), Dr s δ θ r = 0 := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  have hint : IntegrableOn (Dr s δ θ) (Ioi 0) := by
    refine (integrableOn_Dr_bound s δ (θ₁ := |θ|) hθ (abs_nonneg θ) hs).mono'
      ((continuousOn_Dr s δ θ).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr' : (0:ℝ) < r := hr
    refine (norm_Dr_le s δ θ r hr').trans ?_
    exact mul_le_mul_of_nonneg_right (norm_Jr_le s δ hr' le_rfl (by linarith [Real.pi_pos]))
      (by positivity)
  have hs2 : (0:ℝ) < (s + 2).re := by simp; linarith
  have hcont : ContinuousWithinAt (Pr s δ θ) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold Pr
    exact ((Complex.continuousAt_ofReal_cpow_const 0 (s + 2) (Or.inl hs2)).mul
      continuousAt_const).mul (by fun_prop)
  have hlim : Tendsto (Pr s δ θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) hc).const_mul
      (Real.exp (|θ| * |s.im|))
    rw [mul_zero] at h
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_Pr s δ θ hr]
    have hJ := norm_Jr_le s δ hr (le_refl |θ|) (by linarith [Real.pi_pos])
    rw [norm_Jr s δ θ hr] at hJ
    have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
      rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    rw [e1]
    calc r ^ (s.re + 1) * r * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)
        = r * (r ^ (s.re + 1) * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)) := by ring
      _ ≤ r * (Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r))) :=
          mul_le_mul_of_nonneg_left hJ hr.le
      _ = Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) * r *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r)) := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr => hasDerivAt_Pr_r s δ θ hr)
    (hint.const_mul (-I)) hlim
  have hP0 : Pr s δ θ 0 = 0 := by
    unfold Pr
    rw [Complex.ofReal_zero, Complex.zero_cpow (by intro h; rw [h] at hs2; simp at hs2)]
    simp
  rw [hP0, sub_zero, integral_const_mul] at h
  have hI : (-I : ℂ) ≠ 0 := by simp
  exact (mul_eq_zero.1 h).resolve_left hI

/-! ## The rotated integral does not depend on `θ` -/

/-- The rotated integral `∫₀^∞ Jr dr`; at `θ = 0` it is `G_δ(s)`. -/
noncomputable def Gr (s : ℂ) (δ θ : ℝ) : ℂ := ∫ r in Ioi (0:ℝ), Jr s δ θ r

theorem hasDerivAt_Gr (s : ℂ) (δ : ℝ) {θ₀ : ℝ} (hθ : |θ₀| < π / 4) (hs : -2 < s.re) :
    HasDerivAt (fun θ => Gr s δ θ) 0 θ₀ := by
  set ε := (π / 4 - |θ₀|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set θ₁ := |θ₀| + ε with hθ₁def
  have hθ₁ : θ₁ < π / 4 := by rw [hθ₁def, hε]; linarith
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁def]; positivity
  have hball : ∀ θ ∈ Metric.ball θ₀ ε, |θ| ≤ θ₁ := fun θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have := abs_sub_abs_le_abs_sub θ θ₀
    rw [hθ₁def]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun θ r => Jr s δ θ r) (F' := fun θ r => Dr s δ θ r) (x₀ := θ₀)
    (bound := fun r => Real.exp (θ₁ * |s.im|) * (r ^ (s.re + 1) *
      Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r))
    (Metric.ball_mem_nhds θ₀ hε0)
    (Filter.Eventually.of_forall fun θ =>
      (continuousOn_Jr s δ θ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_Jr s δ hθ hs)
    ((continuousOn_Dr s δ θ₀).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr θ hθ => by
      have hr' : (0:ℝ) < r := hr
      refine (norm_Dr_le s δ θ r hr').trans ?_
      exact mul_le_mul_of_nonneg_right
        (norm_Jr_le s δ hr' (hball θ hθ) (by linarith [Real.pi_pos])) (by positivity)))
    (integrableOn_Dr_bound s δ hθ₁ hθ₁0 hs)
    (Filter.Eventually.of_forall fun r θ _ => hasDerivAt_Jr_theta s δ r θ)
  have h2 := h.2
  rw [integral_Dr_eq_zero s δ hθ hs] at h2
  exact h2

theorem Gr_eq (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    Gr s δ θ = Gr s δ 0 := by
  have hmem : ∀ {t : ℝ}, |t| < π / 4 → t ∈ Ioo (-(π / 4)) (π / 4) := fun {t} h =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := (convex_Ioo (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ => Gr s δ θ) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun t (ht : t ∈ Ioo (-(π / 4)) (π / 4)) => (hasDerivAt_Gr s δ (abs_lt.2 ⟨ht.1, ht.2⟩) hs).hasDerivWithinAt)
    (fun _ _ => by simp) (hmem (by rw [abs_zero]; positivity)) (hmem hθ)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-! ## The bound -/

theorem norm_Gr_le (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) := by
  rw [← Gr_eq s δ hθ hs, Gr]
  have hc : 0 < Real.cos (2 * θ) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith [neg_abs_le θ, Real.pi_pos],
      by linarith [le_abs_self θ]⟩
    positivity
  have hi := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ| * |Real.sin θ|)
    (by linarith) hc
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_))
  have hr' : (0:ℝ) < r := hr
  rw [norm_Jr s δ θ hr', mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr'.le _)
  have h1 : -θ * s.im = -(|θ| * |s.im|) := by
    rw [← abs_mul, abs_of_nonneg hsg]; ring
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * |Real.sin θ| * r := by
    have : |2 * π * δ * r * Real.sin θ| = 2 * π * |δ| * |Real.sin θ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr']
      ring
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  rw [h1]; nlinarith

/-! ## A Gaussian integral -/

theorem integral_gauss_odd {c : ℝ} : ∫ u : ℝ, u * Real.exp (-(c / 2) * u ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at h ⊢
  linarith

theorem integral_gauss_sq {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-(c / 2) * u ^ 2) = √π / (c * √(c / 2)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h := integral_comp_abs (f := fun y : ℝ => y ^ 2 * Real.exp (-(c / 2) * y ^ 2))
  simp only [sq_abs] at h
  rw [h]
  have hG := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c / 2) (by norm_num)
    (by norm_num) hc2
  have e1 : ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) * Real.exp (-(c / 2) * x ^ (2:ℝ)) =
      ∫ x in Ioi (0:ℝ), x ^ 2 * Real.exp (-(c / 2) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_two]
  rw [← e1, hG]
  have hΓ : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2:ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hr : (c / 2) ^ (-((2:ℝ) + 1) / 2) = 1 / (c / 2 * √(c / 2)) := by
    rw [show -((2:ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hc2.le,
      Real.rpow_add hc2, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hΓ, hr]
  have : 0 < √(c / 2) := Real.sqrt_pos.2 hc2
  field_simp

/-- `∫₀^∞ r^p e^{-c r²/2 + b r} dr ≤ e^{b²/2c} ((1 + (b/c)²) √(2π/c) + √π/(c√(c/2)))` for
`0 ≤ p ≤ 2`. -/
theorem integral_rpow_exp_quad_le {p c b : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hc : 0 < c) :
    ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * ((1 + (b / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2))) := by
  have hc2 : 0 < c / 2 := half_pos hc
  set r₀ := b / c with hr₀
  -- the comparison function on `ℝ`
  set g : ℝ → ℝ := fun u => (1 + (u + r₀) ^ 2) * Real.exp (-(c / 2) * u ^ 2) with hg
  have i0 : Integrable fun u : ℝ => Real.exp (-(c / 2) * u ^ 2) := integrable_exp_neg_mul_sq hc2
  have i1 : Integrable fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2) := integrable_mul_exp_neg_mul_sq hc2
  have i2 : Integrable fun u : ℝ => u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hc2 (s := 2) (by norm_num)
    simpa only [Real.rpow_two] using this
  have hgexp : g = fun u => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    ext u; simp only [hg]; ring
  have ig : Integrable g := by
    rw [hgexp]; exact ((i0.const_mul _).add (i1.const_mul _)).add i2
  have iA : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) := i0.const_mul _
  have iB : Integrable fun u : ℝ => (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := i1.const_mul _
  have iAB : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := iA.add iB
  have hgint : ∫ u, g u = (1 + r₀ ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    have e : ∫ u, g u = ∫ u, ((1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
        (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2)) := by
      rw [hgexp]
    rw [e, integral_add iAB i2, integral_add iA iB, integral_const_mul, integral_const_mul,
      integral_gaussian, integral_gauss_odd, integral_gauss_sq hc]
    ring
  -- translate
  have htr : ∫ r, g (r - r₀) = ∫ u, g u := integral_sub_right_eq_self g r₀
  have ig' : Integrable fun r => g (r - r₀) := ig.comp_sub_right r₀
  have hpt : ∀ r ∈ Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r hr => by
    have hr' : (0:ℝ) < r := hr
    have hrp : r ^ p ≤ 1 + r ^ 2 := by
      rcases le_total r 1 with h | h
      · have := Real.rpow_le_one hr'.le h hp0; nlinarith [sq_nonneg r]
      · have := Real.rpow_le_rpow_of_exponent_le h hp2
        rw [Real.rpow_two] at this; linarith
    have he : -(c / 2) * r ^ 2 + b * r = b ^ 2 / (2 * c) + -(c / 2) * (r - r₀) ^ 2 := by
      rw [hr₀]; field_simp; ring
    simp only [hg, sub_add_cancel]
    rw [he, Real.exp_add]
    have h0 : 0 ≤ Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2) := by positivity
    calc r ^ p * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2))
        ≤ (1 + r ^ 2) * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2)) :=
          mul_le_mul_of_nonneg_right hrp h0
      _ = _ := by ring
  have hgnn : ∀ r, 0 ≤ Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r => by
    simp only [hg]; positivity
  calc ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r)
      ≤ ∫ r in Ioi (0:ℝ), Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_mono_on (integrableOn_rpow_mul_exp_quad (by linarith) hc2)
          (ig'.const_mul _).integrableOn
          measurableSet_Ioi hpt
    _ ≤ ∫ r, Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_le_integral (ig'.const_mul _) (Filter.Eventually.of_forall hgnn)
    _ = _ := by rw [integral_const_mul, htr, hgint]

/-! ## Closed-form bound for a rotation angle `θ ∈ [0, π/4)` -/

theorem norm_Gr_le_closed (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 4)
    (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(θ * |s.im|)) *
      (Real.exp ((2 * π * |δ| * Real.sin θ) ^ 2 / (2 * Real.cos (2 * θ))) *
        ((1 + (2 * π * |δ| * Real.sin θ / Real.cos (2 * θ)) ^ 2) * √(π / (Real.cos (2 * θ) / 2)) +
          √π / (Real.cos (2 * θ) * √(Real.cos (2 * θ) / 2)))) := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set θ' := if 0 ≤ s.im then θ else -θ with hθ'
  have habs : |θ'| = θ := by rw [hθ']; split_ifs <;> simp [abs_of_nonneg hθ0]
  have hcos : Real.cos (2 * θ') = Real.cos (2 * θ) := by
    rw [hθ']; split_ifs
    · rfl
    · rw [mul_neg, Real.cos_neg]
  have hsin' : |Real.sin θ'| = Real.sin θ := by
    rw [hθ']; split_ifs
    · exact abs_of_nonneg hsin
    · rw [Real.sin_neg, abs_neg, abs_of_nonneg hsin]
  have hsg : 0 ≤ θ' * s.im := by
    rw [hθ']; split_ifs with h
    · exact mul_nonneg hθ0 h
    · push Not at h; nlinarith
  have h1 := norm_Gr_le s δ (θ := θ') (by rw [habs]; exact hθ) (by linarith) hsg
  rw [habs, hcos, hsin'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h2 := integral_rpow_exp_quad_le (p := s.re + 1) (c := Real.cos (2 * θ))
    (b := 2 * π * |δ| * Real.sin θ) (by linarith) (by linarith) hc
  convert h2 using 3

/-! ## The two regimes of [H, Cor 8.0.2] (`k = 2`) -/

theorem sin_028_le : Real.sin 0.28 ≤ 0.27635855 := by
  have h := Real.sin_bound (x := 0.28) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.28)] at h
  have := (abs_le.1 h).2
  norm_num at this ⊢; linarith

theorem cos_two_mul_eq (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring

theorem sqrt_consts {c : ℝ} (hc1 : 0.84725 ≤ c) :
    √(π / (c / 2)) ≤ 2.7233 ∧ √π / (c * √(c / 2)) ≤ 3.2143 := by
  have hc0 : 0 < c := by linarith
  have hpi := Real.pi_lt_d6
  constructor
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]; nlinarith
  · have h1 : √π ≤ 1.77246 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have h2 : 0.65086 ≤ √(c / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc1 h2 (by norm_num) hc0.le]

/-- **Regime `|τ| ≥ (3/2)(πδ)²`** ([H, Cor 8.0.2], `κ_{2,1}`): `|G_δ(s)| ≤ 0.892 |τ| e^{-0.1598|τ|}`. -/
theorem norm_G_le_regimeB (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) (hτ : 50 ≤ |s.im|)
    (hδ : 3 / 2 * (π * δ) ^ 2 ≤ |s.im|) :
    ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hθ : (0.28 : ℝ) < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ (θ := 0.28) (by norm_num) hθ hs0 hs1
  have hS := sin_028_le
  have hS0 : 0 ≤ Real.sin 0.28 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hc := cos_two_mul_eq 0.28
  set S := Real.sin 0.28
  set c := Real.cos (2 * 0.28)
  set τ := |s.im|
  have hS2 : S ^ 2 ≤ 0.0763741 := by nlinarith
  have hc1 : 0.847251 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hδ2 : π ^ 2 * δ ^ 2 ≤ 2 / 3 * τ := by nlinarith
  -- the exponent
  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.120192 * τ := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc1 hτ0]
  -- the prefactor
  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.28373 * τ := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hc2 : 0.717834 ≤ c ^ 2 := by nlinarith
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc2 hτ0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤ 0.892 * τ := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(0.28 * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1598 * τ) * (0.892 * τ) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Regime `|τ| < (3/2)(πδ)²`** ([H, Cor 8.0.2], `κ_{2,0}`): with `y = |τ|/(π|δ|) ≥ 10`,
`|G_δ(s)| ≤ 0.588 y² e^{-0.1065 y²}`. -/
theorem norm_G_le_regimeA (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1)
    (hy : 10 * π * |δ| ≤ |s.im|) (hm : |s.im| < 3 / 2 * (π * δ) ^ 2) :
    ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
      Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  set τ := |s.im| with hτdef
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have hδ0 : δ ≠ 0 := by
    rintro rfl; simp at hm; linarith
  set D := π ^ 2 * δ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hy2 : (τ / (π * |δ|)) ^ 2 = τ ^ 2 / D := by rw [div_pow, mul_pow, sq_abs δ]
  rw [hy2]
  have hm' : τ < 1.5 * D := by rw [hD]; nlinarith [hm]
  have hyD : 100 * D ≤ τ ^ 2 := by
    have := mul_le_mul hy hy (by positivity) hτ0
    have e : 10 * π * |δ| * (10 * π * |δ|) = 100 * D := by rw [hD, ← sq_abs δ]; ring
    nlinarith
  set θ := 0.1866 * τ / D with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 0.2799 := by rw [hθ, div_le_iff₀ hD0]; nlinarith
  have hθπ : θ < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ hθ0 hθπ hs0 hs1
  have hSb := Real.sin_bound (x := θ) (by rw [abs_of_nonneg hθ0]; linarith)
  rw [abs_of_nonneg hθ0] at hSb
  have hSup := (abs_le.1 hSb).2
  have hS0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hSθ : Real.sin θ ≤ θ := Real.sin_le hθ0
  have hc := cos_two_mul_eq θ
  set S := Real.sin θ with hSdef
  set c := Real.cos (2 * θ) with hcdef
  set u := θ ^ 2 with hu
  have hu1 : u ≤ 0.0783441 := by
    rw [hu]; have := pow_le_pow_left₀ hθ0 hθ1 2; norm_num at this; linarith
  have hu0 : 0 ≤ u := sq_nonneg _
  set B := 1 - 0.165883 * u with hB
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hA : S ≤ θ * B := by
    have h5 : θ ^ 5 / 100 ≤ θ * (0.00078367 * u) := by
      have : θ ^ 5 = θ * u ^ 2 := by rw [hu]; ring
      rw [this]
      nlinarith [mul_nonneg hθ0 (mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 0.078367 - u))]
    have e3 : θ ^ 3 = θ * u := by rw [hu]; ring
    rw [hB]; nlinarith
  have hkey : S ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 * u := by
    have h1 : S ^ 2 ≤ u * B ^ 2 := by
      calc S ^ 2 ≤ (θ * B) ^ 2 := pow_le_pow_left₀ hS0 hA 2
        _ = u * B ^ 2 := by rw [hu]; ring
    have h2 : B ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 := by
      have hq : 0 ≤ 1.968654 - 0.730739 * (u + 0.0783441) := by linarith
      rw [hB]
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) hq, mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1 + 2.30042 * u)
    have h4 := mul_le_mul_of_nonneg_left h2 hu0
    calc S ^ 2 * (1 + 2.30042 * u) ≤ u * B ^ 2 * (1 + 2.30042 * u) := h3
      _ = u * (B ^ 2 * (1 + 2.30042 * u)) := by ring
      _ ≤ u * 1.15021 := h4
      _ = 1.15021 * u := by ring
  have hS2 : S ^ 2 ≤ 0.0763529 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hu0]
  have hc1 : 0.84729 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hY : 100 ≤ τ ^ 2 / D := by rw [le_div_iff₀ hD0]; linarith
  have hY0 : 0 ≤ τ ^ 2 / D := by positivity
  have hDu : D * u = 0.1866 ^ 2 * (τ ^ 2 / D) := by
    rw [hu, hθ]; field_simp
  have e4 : (2 * π * |δ| * S) ^ 2 = 4 * D * S ^ 2 := by
    rw [hD, mul_pow, mul_pow, mul_pow, sq_abs]; ring
  -- the exponent
  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.0801 * (τ ^ 2 / D) := by
    rw [e4, div_le_iff₀ (by positivity)]
    have hSc : S ^ 2 ≤ 1.15021 * u * c := by rw [hc]; nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * D * (1.15021 * u * c) := by gcongr
      _ = 4.60084 * (D * u) * c := by ring
      _ = 4.60084 * (0.1866 ^ 2 * (τ ^ 2 / D)) * c := by rw [hDu]
      _ ≤ 0.0801 * (τ ^ 2 / D) * (2 * c) := by nlinarith [mul_nonneg hY0 hc0.le]
  have hθτ : θ * τ = 0.1866 * (τ ^ 2 / D) := by rw [hθ]; ring
  -- the prefactor
  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.19402 * (τ ^ 2 / D) := by
    rw [div_pow, div_le_iff₀ (by positivity), e4]
    have hSu : S ^ 2 ≤ u := by rw [hu]; exact pow_le_pow_left₀ hS0 hSθ 2
    have hc2 : 0.7179 ≤ c ^ 2 := by nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * (D * u) := by nlinarith [mul_le_mul_of_nonneg_left hSu hD0.le]
      _ = 4 * (0.1866 ^ 2 * (τ ^ 2 / D)) := by rw [hDu]
      _ ≤ 0.19402 * (τ ^ 2 / D) * c ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 hY0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤
      0.588 * (τ ^ 2 / D) := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(θ * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1065 * (τ ^ 2 / D)) * (0.588 * (τ ^ 2 / D)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

/-! ## `Gr s δ 0` is the Mellin transform of `t² e^{-t²/2} e(δt)` -/

theorem Gr_zero_eq (s : ℂ) (δ : ℝ) :
    Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]
  push_cast
  rw [Complex.exp_add]
  ring_nf

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/GMellin.lean ===== -/

/-!
# `G_δ(s)` as a Mellin transform: holomorphy and a uniform bound on `−1/2 ≤ ℜs ≤ 3/2`

`fδ δ t = t² e^{−t²/2} e(δt)`; `mellin (fδ δ) = G_δ = Gr · δ 0`. It is holomorphic on `ℜs > −2`
(Mathlib's `mellin_differentiableAt_of_isBigO_rpow_exp`), and on `−1/2 ≤ ℜs ≤ 3/2`
`|G_δ(s)| ≤ K_δ e^{−0.28|ℑs|}` with `K_δ = ∫₀^∞ (r^{1/2} + r^{5/2}) e^{−cos(0.56) r²/2 + 2π|δ| sin(0.28) r} dr`
(the rotation `t = re^{±0.28i}`).
-/

open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology

namespace TernaryGoldbach.Explicit

/-- `t² e^{−t²/2} e(δt)`. -/
noncomputable def fδ (δ t : ℝ) : ℂ :=
  ((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)

theorem mellin_fδ (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [Gr_zero_eq, mellin]
  rfl

theorem norm_fδ (δ t : ℝ) : ‖fδ δ t‖ = t ^ 2 * Real.exp (-t ^ 2 / 2) := by
  rw [fδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : ‖cexp (2 * π * I * δ * t)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, mul_one]

theorem continuous_fδ (δ : ℝ) : Continuous (fδ δ) := by
  unfold fδ; fun_prop

theorem fδ_isBigO_top (δ : ℝ) : fδ δ =O[atTop] fun t => Real.exp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 4) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_fδ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  -- `t² e^{−t²/2} ≤ e^4 e^{−t}`: `t² ≤ e^t` and `−t²/2 + 2t ≤ 2`
  have h1 : t ^ 2 ≤ 2 * Real.exp t := by
    have := Real.quadratic_le_exp_of_nonneg ht
    nlinarith [Real.exp_pos t]
  have h2 : Real.exp t * Real.exp (-t ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-1 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 2)])
  have h3 : 2 * Real.exp 2 ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have := Real.add_one_le_exp (2:ℝ)
    nlinarith [Real.exp_pos 2]
  calc t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ 2 * Real.exp t * Real.exp (-t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * (Real.exp t * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp 2 * Real.exp (-1 * t)) := by gcongr
    _ = 2 * Real.exp 2 * Real.exp (-1 * t) := by ring
    _ ≤ Real.exp 4 * Real.exp (-1 * t) := by gcongr

theorem fδ_isBigO_bot (δ : ℝ) : fδ δ =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_fδ, neg_neg, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _), one_mul,
    Real.rpow_two]
  have : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  nlinarith [sq_nonneg t]

/-- `G_δ` is holomorphic on `ℜs > −2`. -/
theorem differentiableAt_G (δ : ℝ) {s : ℂ} (hs : -2 < s.re) :
    DifferentiableAt ℂ (fun s => Gr s δ 0) s := by
  have h := mellin_differentiableAt_of_isBigO_rpow_exp (f := fδ δ) (a := 1) (b := -2) one_pos
    ((continuous_fδ δ).locallyIntegrable.locallyIntegrableOn _) (fδ_isBigO_top δ) (fδ_isBigO_bot δ) hs
  have e : mellin (fδ δ) = fun s => Gr s δ 0 := funext (mellin_fδ δ)
  rwa [e] at h

/-- The constant `K_δ`. -/
noncomputable def Kδ (δ : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), (r ^ (1 / 2 : ℝ) + r ^ (5 / 2 : ℝ)) *
    Real.exp (-(Real.cos (2 * 0.28) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin 0.28|) * r)

theorem cos_056_pos : 0 < Real.cos (2 * 0.28) / 2 := by
  have := Real.cos_pos_of_mem_Ioo (x := 2 * 0.28) ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  positivity

/-- **`|G_δ(s)| ≤ K_δ e^{−0.28|ℑs|}`** on `−1/2 ≤ ℜs ≤ 3/2`. -/
theorem norm_G_le_strip (δ : ℝ) {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) :
    ‖Gr s δ 0‖ ≤ Kδ δ * Real.exp (-(0.28 * |s.im|)) := by
  set θ : ℝ := if 0 ≤ s.im then 0.28 else -0.28 with hθ
  have habs : |θ| = 0.28 := by rw [hθ]; split_ifs <;> norm_num
  have hθ4 : |θ| < π / 4 := by rw [habs]; linarith [Real.pi_gt_three]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by norm_num) h
    · push Not at h; nlinarith
  have hcos : Real.cos (2 * θ) = Real.cos (2 * 0.28) := by
    rw [hθ]; split_ifs
    · rfl
    · rw [show (2:ℝ) * -0.28 = -(2 * 0.28) by ring, Real.cos_neg]
  have hsin : |Real.sin θ| = |Real.sin 0.28| := by
    rw [hθ]; split_ifs
    · rfl
    · rw [Real.sin_neg, abs_neg]
  have h := norm_Gr_le s δ hθ4 (by linarith) hsg
  rw [habs, hcos, hsin] at h
  refine h.trans ?_
  rw [mul_comm (Kδ δ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hc := cos_056_pos
  have hi1 := integrableOn_rpow_mul_exp_quad (p := 1 / 2) (b := 2 * π * |δ| * |Real.sin 0.28|)
    (by norm_num) hc
  have hi2 := integrableOn_rpow_mul_exp_quad (p := 5 / 2) (b := 2 * π * |δ| * |Real.sin 0.28|)
    (by norm_num) hc
  have hi : IntegrableOn (fun r : ℝ => (r ^ (1 / 2 : ℝ) + r ^ (5 / 2 : ℝ)) *
      Real.exp (-(Real.cos (2 * 0.28) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin 0.28|) * r)) (Ioi 0) := by
    have := hi1.add hi2
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_quad (by linarith) hc) hi measurableSet_Ioi
    fun r hr => ?_
  have hr' : (0:ℝ) < r := hr
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases le_total r 1 with hr1 | hr1
  · have := Real.rpow_le_rpow_of_exponent_ge hr' hr1 (show (1 / 2 : ℝ) ≤ s.re + 1 by linarith)
    have := Real.rpow_nonneg hr'.le (5 / 2 : ℝ)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hr1 (show s.re + 1 ≤ 5 / 2 by linarith)
    have := Real.rpow_nonneg hr'.le (1 / 2 : ℝ)
    linarith

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/Landau.lean ===== -/

/-!
# Landau's lemma: `f'/f` near a point, minus the nearby zeros, is small

For `f` entire with `f(c) ≠ 0` and `|f| ≤ B` on `|z − c| ≤ R`:
`|f'/f(z) − Σ_{|ρ − c| < R/2} m_ρ/(z − ρ)| ≤ 48 log(B/|f(c)|)/R` for `|z − c| ≤ R/4`
([MV07, Lemma 6.3], with explicit constants). Proof: factor `f = P_in · g` on `|z − c| ≤ R`
(`MeromorphicOn.extract_zeros_poles`), bound `|g/g(c)| ≤ B/|f(c)|` by the maximum principle, take
`h = log(g/g(c))` on `|z − c| < R/2`, and apply Borel–Carathéodory and a Cauchy estimate to `h`.
-/

open Complex Metric Set Filter Topology

namespace TernaryGoldbach.Explicit

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- The divisor of `f` on `closedBall c R`. -/
noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)

theorem divB_finite (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
  (divB f c R).finiteSupport (isCompact_closedBall c R)

/-- The zeros of `f` in `‖u − c‖ < r` among those in `closedBall c R`. -/
noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  (divB_finite f c R).toFinset.filter fun u => ‖u - c‖ < r

theorem preperfect_closedBall (hR : 0 < R) : Preperfect (closedBall c R) := by
  rw [← closure_ball c hR.ne']
  exact (isOpen_ball.preperfect).perfect_closure.acc

/-- **Factorization**: `f = (Π_{|u − c| < R/2} (z − u)^{m_u}) · g` on `closedBall c R`, `g` analytic
there and zero-free on `ball c (R/2)`. -/
theorem factor_ball (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall c R,
        f z = (∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
  have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ (u : ℂ)) hc0
    intro h
    apply this
    cases hk : analyticOrderAt f u <;> simp_all
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (divB_finite f c R)
  set D := divB f c R with hD
  set S := (divB_finite f c R).toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  -- the factorized rational function as a finite product
  have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
    intro z
    rw [Function.FactorizedRational.finprod_eq_fun (divB_finite f c R)]
    simp only
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, zpow_zero]
  -- genuine equality on the closed ball
  have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
    intro z hz
    have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
      refine AnalyticAt.mul ?_ (hg z hz)
      exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
    have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
        (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
      refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [hP w]
    have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hPa.meromorphicAt hz (preperfect_closedBall hR) hfg'
    exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)
  -- split off the zeros outside `R/2`
  set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
  refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z hz)
    exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
    intro h
    rw [sub_eq_zero] at h
    rw [Finset.mem_filter] at hu
    rw [mem_ball, dist_eq_norm, h] at hz
    exact hu.2 hz
  · intro z hz
    rw [heq z hz, zerosIn, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]

/-- The zero-polynomial `Π_{u ∈ Z} (z − u)^{m_u}`. -/
noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat

theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩

theorem ne_of_mem_zerosIn (hf : Differentiable ℂ f) (hfc : f c ≠ 0) {u : ℂ} {r : ℝ}
    (hu : u ∈ zerosIn f c R r) : u ≠ c := by
  rintro rfl
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ closedBall u R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall u R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfc]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

theorem logDeriv_Pin {z : ℂ} (hz : ∀ u ∈ zerosIn f c R (R / 2), z ≠ u) :
    logDeriv (Pin f c R) z = ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
  have e : Pin f c R = fun w : ℂ => ∏ u ∈ zerosIn f c R (R / 2), (w - u) ^ (divB f c R u).toNat := by
    ext w; simp [Pin, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
    (fun u _ => (differentiableAt_id.sub_const u).pow _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
  rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const, deriv_id'']
  ring

set_option maxHeartbeats 1000000 in
/-- **Landau's lemma.** `f` entire, `f(c) ≠ 0`, `|f| ≤ B` on `|z − c| ≤ R`, `|f(c)| < B`. For
`|z − c| ≤ R/4` with `f(z) ≠ 0`:
`|f'(z)/f(z) − Σ_{|ρ−c|<R/2} m_ρ/(z − ρ)| ≤ 48 log(B/|f(c)|)/R`. -/
theorem landau (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) {B : ℝ}
    (hB : ∀ z ∈ closedBall c R, ‖f z‖ ≤ B) (hBc : ‖f c‖ < B) {z : ℂ} (hz : z ∈ closedBall c (R / 4))
    (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u)‖ ≤
      48 * Real.log (B / ‖f c‖) / R := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set A := Real.log (B / ‖f c‖) with hA
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hA0 : 0 < A := Real.log_pos (by rw [one_lt_div hfc0]; exact hBc)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfg' : ∀ w ∈ closedBall c R, f w = Pin f c R w * g w := hfg
  -- `P(c) ≠ 0`, `g(c) ≠ 0`
  have hPc : Pin f c R c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_zerosIn hf hfc hu).symm)
  have hgc : g c ≠ 0 := hg0 c (mem_ball_self (by linarith))
  -- maximum principle: `|g| ≤ (B/|f c|)|g c|` on the closed ball
  have hgd : DifferentiableOn ℂ g (closedBall c R) := hg.differentiableOn
  have hmax : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B / ‖Pin f c R c‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ g (ball c R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR.ne']; exact hgd
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun v hv => ?_)
      (by rw [closure_ball c hR.ne']; exact hw)
    rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hv
    have hvR : v ∈ closedBall c R := by rw [mem_closedBall, dist_eq_norm, hv]
    have hPv : ‖Pin f c R c‖ ≤ ‖Pin f c R v‖ := by
      simp only [Pin, norm_prod, norm_pow]
      refine Finset.prod_le_prod ?_ ?_
      · intro u hu; positivity
      · intro u hu
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        have h1 := (mem_zerosIn hu).1
        have h2 : ‖v - c‖ ≤ ‖v - u‖ + ‖u - c‖ := by
          calc ‖v - c‖ = ‖(v - u) + (u - c)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev c u]; linarith
    have hPv0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    have := hB v hvR
    rw [hfg' v hvR, norm_mul] at this
    rw [le_div_iff₀ hPv0]
    calc ‖g v‖ * ‖Pin f c R c‖ ≤ ‖g v‖ * ‖Pin f c R v‖ := mul_le_mul_of_nonneg_left hPv (norm_nonneg _)
      _ = ‖Pin f c R v‖ * ‖g v‖ := by ring
      _ ≤ B := this
  have hgc' : ‖g c‖ = ‖f c‖ / ‖Pin f c R c‖ := by
    rw [hfg' c hcR, norm_mul]; field_simp
  -- a logarithm of `g/g(c)` on `ball c (R/2)`
  set r := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ball c r ⊆ closedBall c R := fun w hw =>
    ball_subset_closedBall (ball_subset_ball (by rw [hr]; linarith) hw)
  have hqd : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c r) := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg w (hball hw)
    exact (hga.deriv.differentiableAt.div hga.differentiableAt (hg0 w hw)).differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hqd.isExactOn_ball.with_val_at c 0
  have hexp : ∀ w ∈ ball c r, g w = g c * Complex.exp (H w) := by
    have hE : ∀ w ∈ ball c r, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
      intro w hw
      have hga : HasDerivAt g (deriv g w) w := (hg w (hball hw)).differentiableAt.hasDerivAt
      have := hga.mul (hH w hw).neg.cexp
      refine this.congr_deriv ?_
      have hgw := hg0 w hw
      field_simp
      ring
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (isPreconnected_ball : IsPreconnected (ball c r))
      (f := fun w => g w * Complex.exp (-H w))
      (fun w hw => (hE w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hE w hw).deriv) hw (mem_ball_self hr0)
    simp only [hHc, neg_zero, Complex.exp_zero, mul_one] at h
    calc g w = g w * Complex.exp (-H w) * Complex.exp (H w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = g c * Complex.exp (H w) := by rw [h]
  have hReH : ∀ w ∈ ball c r, (H w).re ≤ A := by
    intro w hw
    have h1 : ‖g w‖ = ‖g c‖ * Real.exp (H w).re := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have h2 := hmax w (hball hw)
    have hgc0 : 0 < ‖g c‖ := norm_pos_iff.2 hgc
    rw [hA, Real.le_log_iff_exp_le (div_pos (by linarith) hfc0)]
    rw [h1, hgc'] at h2
    have hPc0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hPc0] at h2
    rw [le_div_iff₀ hfc0]; linarith
  -- Borel–Carathéodory on `ball c r`
  have hBC : ∀ w ∈ closedBall c (3 * R / 8), ‖H w‖ ≤ 6 * A := by
    intro w hw
    have hFd : DifferentiableOn ℂ (fun v => H (c + v)) (ball 0 r) := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact ((hH _ hv').differentiableAt.comp v
        (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
    have hFre : Set.MapsTo (fun v => H (c + v)) (ball 0 r) {z | z.re ≤ A} := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact hReH _ hv'
    have hwv : w - c ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [hr]; linarith
    have h := Complex.borelCaratheodory_zero hA0 hFd hFre hr0 hwv (by simp [hHc])
    simp only [add_sub_cancel] at h
    have hn : ‖w - c‖ ≤ 3 * R / 8 := by rwa [mem_closedBall, dist_eq_norm] at hw
    refine h.trans ?_
    rw [div_le_iff₀ (by rw [hr]; linarith)]
    rw [hr]; nlinarith [norm_nonneg (w - c)]
  -- Cauchy estimate at `z`
  have hzc : ‖z - c‖ ≤ R / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hzr : z ∈ ball c r := by rw [mem_ball, dist_eq_norm, hr]; linarith
  have hderiv : ‖deriv H z‖ ≤ 6 * A / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ (fun w hw => ?_)
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by linarith : R / 8 ≠ 0)]
      intro w hw
      refine (hH w ?_).differentiableAt.differentiableWithinAt
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, hr]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    · refine hBC w ?_
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
  -- identify `H'(z) = f'/f(z) − P'/P(z)`
  have hzZ : ∀ u ∈ Z, z ≠ u := by
    intro u hu h
    rw [h] at hfz
    apply hfz
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hPz : Pin f c R z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hzZ u hu))
  have hgz : g z ≠ 0 := hg0 z hzr
  have hloc : f =ᶠ[𝓝 z] fun w => Pin f c R w * g w := by
    have : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
    filter_upwards [this] with w hw
    exact hfg' w (ball_subset_closedBall hw)
  have hPd : DifferentiableAt ℂ (Pin f c R) z := by
    have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
    rw [this]
    exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
  have hgd' : DifferentiableAt ℂ g z := (hg z (hball hzr)).differentiableAt
  have hlog : logDeriv f z = logDeriv (Pin f c R) z + deriv H z := by
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    have := logDeriv_mul (f := Pin f c R) (g := g) z hPz hgz hPd hgd'
    change logDeriv (fun w : ℂ => Pin f c R w * g w) z = _
    rw [this, (hH z hzr).deriv, logDeriv_apply g]
  rw [hlog, logDeriv_Pin hzZ, add_sub_cancel_left]
  refine hderiv.trans (le_of_eq ?_)
  field_simp
  ring

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/RectResidue.lean ===== -/

/-!
# Residues on rectangles

`rectInt f z w` is the boundary integral of `f` around the rectangle with corners `z`, `w`
(Mathlib's convention in `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).
* `rectInt_inv_sub`: `∮ ds/(s − ρ) = 2πi` for `ρ` strictly inside (antiderivatives `log(s − ρ)` on
  three sides and `log(ρ − s)` on the left side, and `arg p − arg(−p) = ±π`);
* `rectInt_mul_inv_sub`: Cauchy's formula `∮ g(s)/(s − ρ) ds = 2πi g(ρ)`.
-/

open Complex Set MeasureTheory intervalIntegral Metric
open scoped Real Interval

namespace TernaryGoldbach.Explicit

/-- The boundary integral around the rectangle `[z.re, w.re] × [z.im, w.im]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- `∫_a^b dx/(x + κ) = log(b + κ) − log(a + κ)` if the segment avoids the slit. -/
theorem integral_inv_add_real {a b : ℝ} {κ : ℂ} (h : ∀ x ∈ [[a, b]], (x : ℂ) + κ ∈ slitPlane) :
    ∫ x : ℝ in a..b, ((x : ℂ) + κ)⁻¹ = Complex.log (b + κ) - Complex.log (a + κ) := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + κ)) ((x : ℂ) + κ)⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + κ) 1 x := (hasDerivAt_id x).ofReal_comp.add_const κ
    have := h1.clog_real (h x hx)
    simpa using this
  have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + κ)⁻¹) [[a, b]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
    exact slitPlane_ne_zero (h x hx)
  exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)

/-- `∫_c^d dy/(σ + iy + κ) = −i (log(σ + id + κ) − log(σ + ic + κ))` if the segment avoids the slit. -/
theorem integral_inv_add_imag {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
      simpa using this
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne := slitPlane_ne_zero (h y hy)
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    exact slitPlane_ne_zero (h y hy)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- Same with `log(−·)`: for segments in the left half-plane. -/
theorem integral_inv_add_imag_neg {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], -((σ : ℂ) + y * I + κ) ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (-((σ : ℂ) + d * I + κ)) - Complex.log (-((σ : ℂ) + c * I + κ))) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log (-((σ : ℂ) + y * I + κ)))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => -((σ : ℂ) + y * I + κ)) (-I) y :=
      ((((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ)).add_const κ).neg.congr_deriv
        (by simp)
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne : (σ : ℂ) + y * I + κ ≠ 0 := by
      intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem log_sub_log_neg_of_im_pos {p : ℂ} (hp : 0 < p.im) :
    Complex.log p - Complex.log (-p) = π * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp]
  push_cast; ring

theorem log_sub_log_neg_of_im_neg {p : ℂ} (hp : p.im < 0) :
    Complex.log p - Complex.log (-p) = -(π * I) := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hp]
  push_cast; ring

/-- **`∮ ds/(s − ρ) = 2πi`** for `ρ` strictly inside the rectangle. -/
theorem rectInt_inv_sub {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) : rectInt (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
  unfold rectInt
  -- bottom and top
  have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
      Complex.log (w.re + (z.im * I - ρ)) - Complex.log (z.re + (z.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := z.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
      Complex.log (w.re + (w.im * I - ρ)) - Complex.log (z.re + (w.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := w.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hR : ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (w.re + w.im * I + -ρ) - Complex.log (w.re + z.im * I + -ρ)) := by
    have := integral_inv_add_imag (c := z.im) (d := w.im) (σ := w.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  have hL : ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) := by
    have := integral_inv_add_imag_neg (c := z.im) (d := w.im) (σ := z.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  simp only [smul_eq_mul]
  rw [hB, hT, hR, hL]
  have eTL : Complex.log ((z.re : ℂ) + (w.im * I - ρ)) - Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) =
      π * I := by
    have hp : 0 < ((z.re : ℂ) + (w.im * I - ρ)).im := by simp; linarith
    rw [← log_sub_log_neg_of_im_pos hp]; congr 2; ring
  have eBL : Complex.log ((z.re : ℂ) + (z.im * I - ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ)) =
      -(π * I) := by
    have hp : ((z.re : ℂ) + (z.im * I - ρ)).im < 0 := by simp; linarith
    rw [← log_sub_log_neg_of_im_neg hp]; congr 2; ring
  have e1 : Complex.log ((w.re : ℂ) + w.im * I + -ρ) = Complex.log ((w.re : ℂ) + (w.im * I - ρ)) := by
    congr 1; ring
  have e2 : Complex.log ((w.re : ℂ) + z.im * I + -ρ) = Complex.log ((w.re : ℂ) + (z.im * I - ρ)) := by
    congr 1; ring
  rw [e1, e2]
  have hII : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  linear_combination eTL - eBL + (Complex.log ((w.re : ℂ) + (w.im * I - ρ)) -
    Complex.log ((w.re : ℂ) + (z.im * I - ρ))) * hII -
    (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) * hII

/-! ## Cauchy's formula on rectangles -/

theorem mem_rect_boundary_ne {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) :
    (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
      (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith

/-- `rectInt` is additive (for functions continuous on the boundary). -/
theorem rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hg : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  have hseg1 : ∀ c ∈ [[z.im, w.im]], ∀ φ : ℂ → ℂ,
      ContinuousOn φ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) →
      IntervalIntegrable (fun x : ℝ => φ (x + c * I)) volume z.re w.re := by
    intro c hc φ hφ
    refine ContinuousOn.intervalIntegrable ?_
    refine hφ.comp (by fun_prop) fun x hx => ?_
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, hc⟩
  have hseg2 : ∀ c ∈ [[z.re, w.re]], ∀ φ : ℂ → ℂ,
      ContinuousOn φ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) →
      IntervalIntegrable (fun y : ℝ => φ (c + y * I)) volume z.im w.im := by
    intro c hc φ hφ
    refine ContinuousOn.intervalIntegrable ?_
    refine hφ.comp (by fun_prop) fun y hy => ?_
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hc, hy⟩
  have lz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have lw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have rz : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have rw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  unfold rectInt
  rw [integral_add (hseg1 _ lz f hf) (hseg1 _ lz g hg), integral_add (hseg1 _ lw f hf) (hseg1 _ lw g hg),
    integral_add (hseg2 _ rw' f hf) (hseg2 _ rw' g hg), integral_add (hseg2 _ rz f hf) (hseg2 _ rz g hg)]
  simp only [smul_eq_mul]
  ring

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- `rectInt` is additive when all eight boundary integrals exist. -/
theorem rectInt_add_of_integrable {f g : ℂ → ℂ} {z w : ℂ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
  simp only [smul_eq_mul]
  ring

theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  simp only [h1, h2, h3, h4]

/-- Continuous functions are integrable along the four sides. -/
theorem rect_sides_integrable {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
  · exact ⟨ht, left_mem_uIcc⟩
  · exact ⟨ht, right_mem_uIcc⟩
  · exact ⟨right_mem_uIcc, ht⟩
  · exact ⟨left_mem_uIcc, ht⟩

/-- `(s − ρ)⁻¹` is integrable along the sides when `ρ` is strictly inside. -/
theorem rect_sides_integrable_inv {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
    (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
  exacts [b1 t, b2 t, b3 t, b4 t]

/-- **Cauchy's formula on a rectangle**: `∮ g(s)/(s − ρ) ds = 2πi g(ρ)` for `ρ` strictly inside and
`g` holomorphic on an open set containing the closed rectangle. -/
theorem rectInt_mul_inv_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
    (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
    (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    rectInt (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
    Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
  have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
  have hdc : ContinuousOn (dslope g ρ) R := by
    intro s hs
    by_cases hsρ : s = ρ
    · subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
    · have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
      exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
  have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
      DifferentiableAt ℂ (dslope g ρ) s := by
    intro s hs
    have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
    exact (differentiableAt_dslope_of_ne hs.2).2 hgs
  have h0 : rectInt (dslope g ρ) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
      z w {ρ} (countable_singleton ρ) hdc hdd
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field]
    have : s - ρ ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  rw [rectInt_congr (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
    (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
  obtain ⟨d1, d2, d3, d4⟩ := rect_sides_integrable hdc
  obtain ⟨i1, i2, i3, i4⟩ := rect_sides_integrable_inv h1 h2 h3 h4
  rw [rectInt_add_of_integrable d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
    (i4.const_mul _), h0, zero_add, rectInt_const_mul, rectInt_inv_sub h1 h2 h3 h4]
  ring

/-! ## Integrability along the sides, and the residue theorem for `f'/f · h` -/

theorem rectInt_congr' {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x ∈ [[z.re, w.re]], f (x + z.im * I) = g (x + z.im * I))
    (h2 : ∀ x ∈ [[z.re, w.re]], f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I))
    (h4 : ∀ y ∈ [[z.im, w.im]], f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [integral_congr (fun x hx => h1 x hx), integral_congr (fun x hx => h2 x hx),
    integral_congr (fun y hy => h3 y hy), integral_congr (fun y hy => h4 y hy)]

/-- `F` is integrable along the four sides of the rectangle. -/
def RectIntegrable (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im

theorem RectIntegrable.add {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w)
    (hG : RectIntegrable G z w) : RectIntegrable (fun s => F s + G s) z w :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩

theorem RectIntegrable.const_mul {F : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (c : ℂ) :
    RectIntegrable (fun s => c * F s) z w :=
  ⟨hF.1.const_mul c, hF.2.1.const_mul c, hF.2.2.1.const_mul c, hF.2.2.2.const_mul c⟩

theorem rectIntegrable_of_continuousOn {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : RectIntegrable F z w :=
  rect_sides_integrable hF

theorem rectInt_add' {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (hG : RectIntegrable G z w) :
    rectInt (fun s => F s + G s) z w = rectInt F z w + rectInt G z w :=
  rectInt_add_of_integrable hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2

theorem rectInt_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
    (hF : ∀ i ∈ S, RectIntegrable (F i) z w) :
    rectInt (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectInt (F i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectInt]
  | insert a S ha ih =>
    have hS : RectIntegrable (fun s => ∑ i ∈ S, F i s) z w := by
      have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
          (∀ i ∈ S, IntervalIntegrable (fun t => F i (φ t)) volume a b) →
          IntervalIntegrable (fun t => ∑ i ∈ S, F i (φ t)) volume a b := by
        intro φ a b h
        let ffun : ι → ℝ → ℂ := fun i t => F i (φ t)
        have hh : IntervalIntegrable (∑ i ∈ S, ffun i) volume a b := IntervalIntegrable.sum S h
        have heq : (∑ i ∈ S, ffun i) = (fun t => ∑ i ∈ S, F i (φ t)) := by
          funext t; simp [ffun]
        rw [heq] at hh
        exact hh
      exact ⟨key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.2⟩
    simp only [Finset.sum_insert ha]
    rw [rectInt_add' (hF a (Finset.mem_insert_self a S)) hS,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- The closed rectangle is the union of its interior and its four sides. -/
theorem mem_rect_cases {z w u : ℂ} (hu : u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]) (hzw1 : z.re < w.re)
    (hzw2 : z.im < w.im) :
    (z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im) ∨ u.im = z.im ∨ u.im = w.im ∨
      u.re = w.re ∨ u.re = z.re := by
  rw [mem_reProdIm, Set.uIcc_of_le hzw1.le, Set.uIcc_of_le hzw2.le] at hu
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hu
  rcases a1.lt_or_eq with a1 | a1
  · rcases a2.lt_or_eq with a2 | a2
    · rcases b1.lt_or_eq with b1 | b1
      · rcases b2.lt_or_eq with b2 | b2
        · exact Or.inl ⟨a1, a2, b1, b2⟩
        · exact Or.inr (Or.inr (Or.inl b2))
      · exact Or.inr (Or.inl b1.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl a2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr a1.symm)))

/-- `F` has no zeros on the four sides. -/
def NoZerosOnSides (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  (∀ x ∈ [[z.re, w.re]], F (x + z.im * I) ≠ 0) ∧ (∀ x ∈ [[z.re, w.re]], F (x + w.im * I) ≠ 0) ∧
  (∀ y ∈ [[z.im, w.im]], F (w.re + y * I) ≠ 0) ∧ (∀ y ∈ [[z.im, w.im]], F (z.re + y * I) ≠ 0)

theorem rectIntegrable_mul_inv_sub {h : ℂ → ℂ} {z w u : ℂ}
    (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hu1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) (hu2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u)
    (hu3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) (hu4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) :
    RectIntegrable (fun s => h s * (s - u)⁻¹) z w := by
  have hs := rect_sides_integrable hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu1 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, left_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu2 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, right_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu3 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨right_mem_uIcc, hy⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu4 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨left_mem_uIcc, hy⟩

/-- **Residue theorem for `f'/f · h`** on a rectangle inside `ball c (R/2)`, `f` entire with no zeros
on the sides, `h` holomorphic near the closed rectangle:
`∮ (f'/f) h = 2πi Σ_{zeros ρ strictly inside} m_ρ h(ρ)`. -/
theorem rectInt_logDeriv_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : f c ≠ 0) {z w : ℂ} (hzw1 : z.re < w.re) (hzw2 : z.im < w.im)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ ball c (R / 2)) (hbd : NoZerosOnSides f z w)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsubU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectInt (fun s => logDeriv f s * h s) z w = 2 * π * I *
      ∑ u ∈ (zerosIn f c R (R / 2)).filter
        (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im),
        ((divB f c R u).toNat : ℂ) * h u := by
  classical
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set Rect := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hRect
  have hRb : Rect ⊆ ball c R := hrect.trans (ball_subset_ball (by linarith))
  -- zeros of `f` in `Z` are zeros
  have hfu : ∀ u ∈ Z, f u = 0 := by
    intro u hu
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  -- pointwise decomposition of `f'/f` on the rectangle, away from zeros
  have hdec : ∀ s ∈ Rect, f s ≠ 0 →
      logDeriv f s = ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) / (s - u) + logDeriv g s := by
    intro s hs hfs
    have hsZ : ∀ u ∈ Z, s ≠ u := fun u hu h => hfs (h ▸ hfu u hu)
    have hsb : s ∈ ball c R := hRb hs
    have hsb2 : s ∈ ball c (R / 2) := hrect hs
    have hPs : Pin f c R s ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsZ u hu))
    have hgs : g s ≠ 0 := hg0 s hsb2
    have hloc : f =ᶠ[nhds s] fun w => Pin f c R w * g w := by
      filter_upwards [isOpen_ball.mem_nhds hsb] with v hv
      exact hfg v (ball_subset_closedBall hv)
    have hPd : DifferentiableAt ℂ (Pin f c R) s := by
      have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
      rw [this]
      exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
    have hgd : DifferentiableAt ℂ g s := (hg s (ball_subset_closedBall hsb)).differentiableAt
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    change logDeriv (fun w : ℂ => Pin f c R w * g w) s = _
    rw [logDeriv_mul (f := Pin f c R) (g := g) s hPs hgs hPd hgd, logDeriv_Pin hsZ]
  have hside1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [left_mem_uIcc]⟩
  have hside2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [right_mem_uIcc]⟩
  have hside3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [right_mem_uIcc], by simpa using hy⟩
  have hside4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [left_mem_uIcc], by simpa using hy⟩
  set F : ℂ → ℂ := fun s => (∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) +
    logDeriv g s * h s with hF
  have hpt : ∀ s ∈ Rect, f s ≠ 0 → logDeriv f s * h s = F s := by
    intro s hs hfs
    have hsum :
        (∑ u ∈ Z, ((divB f c R u).toNat : ℂ) / (s - u) * h s) =
          ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹) := by
      apply Finset.sum_congr (s₁ := Z) (s₂ := Z) rfl
      intro u _
      rw [div_eq_mul_inv, mul_assoc, mul_comm (s - u)⁻¹]
    rw [hdec s hs hfs, add_mul, Finset.sum_mul, hsum]
  obtain ⟨b1, b2, b3, b4⟩ := hbd
  rw [rectInt_congr' (g := F) (fun x hx => hpt _ (hside1 x hx) (b1 x hx))
    (fun x hx => hpt _ (hside2 x hx) (b2 x hx)) (fun y hy => hpt _ (hside3 y hy) (b3 y hy))
    (fun y hy => hpt _ (hside4 y hy) (b4 y hy))]
  have hhc : ContinuousOn h Rect := hh.continuousOn.mono hsubU
  -- `u ∈ Z` is not on the sides
  have hnot : ∀ u ∈ Z, (∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) ∧
      (∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u) ∧
      (∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) ∧ (∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) := by
    intro u hu
    have hzero : f u = 0 := hfu u hu
    have ne_of_nonzero (v : ℂ) (hv : f v ≠ 0) : v ≠ u :=
      fun e => hv (Eq.trans (congrArg f e) hzero)
    exact ⟨fun x hx => ne_of_nonzero _ (b1 x hx),
      fun x hx => ne_of_nonzero _ (b2 x hx),
      fun y hy => ne_of_nonzero _ (b3 y hy),
      fun y hy => ne_of_nonzero _ (b4 y hy)⟩
  have hint_u : ∀ u ∈ Z, RectIntegrable (fun s => h s * (s - u)⁻¹) z w := fun u hu =>
    rectIntegrable_mul_inv_sub hhc (hnot u hu).1 (hnot u hu).2.1 (hnot u hu).2.2.1 (hnot u hu).2.2.2
  -- `g'/g · h` is holomorphic on the rectangle
  have hgdiff : DifferentiableOn ℂ (fun s => logDeriv g s * h s) Rect := by
    intro s hs
    have hga : AnalyticAt ℂ g s := hg s (ball_subset_closedBall (hRb hs))
    have hgs : g s ≠ 0 := hg0 s (hrect hs)
    have hhs : DifferentiableAt ℂ h s := hh.differentiableAt (hU.mem_nhds (hsubU hs))
    have : DifferentiableAt ℂ (logDeriv g) s := by
      have e : logDeriv g = fun s => deriv g s / g s := rfl
      rw [e]; exact hga.deriv.differentiableAt.div hga.differentiableAt hgs
    exact (this.mul hhs).differentiableWithinAt
  have hint_g : RectIntegrable (fun s => logDeriv g s * h s) z w :=
    rectIntegrable_of_continuousOn hgdiff.continuousOn
  have hint_sum : RectIntegrable (fun s => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) z w := by
    have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
        (∀ u ∈ Z, IntervalIntegrable (fun t => h (φ t) * (φ t - u)⁻¹) volume a b) →
        IntervalIntegrable (fun t => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹))
          volume a b := by
      intro φ a b hφ
      let gfun : ℂ → ℝ → ℂ := fun u t => ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹)
      have hh : IntervalIntegrable (∑ u ∈ Z, gfun u) volume a b :=
        IntervalIntegrable.sum Z fun u hu => (hφ u hu).const_mul ((divB f c R u).toNat : ℂ)
      have heq : (∑ u ∈ Z, gfun u) = (fun t => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹)) := by
        funext t; simp [gfun]
      rw [heq] at hh
      exact hh
    exact ⟨key _ _ _ fun u hu => (hint_u u hu).1, key _ _ _ fun u hu => (hint_u u hu).2.1,
      key _ _ _ fun u hu => (hint_u u hu).2.2.1, key _ _ _ fun u hu => (hint_u u hu).2.2.2⟩
  have hg0' : rectInt (fun s => logDeriv g s * h s) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s : ℂ => logDeriv g s * h s) z w hgdiff
  rw [hF, rectInt_add' hint_sum hint_g, hg0', add_zero,
    rectInt_finset_sum Z _ fun u hu => (hint_u u hu).const_mul _]
  simp only [rectInt_const_mul]
  -- each term
  have hterm : ∀ u ∈ Z, ((divB f c R u).toNat : ℂ) * rectInt (fun s => h s * (s - u)⁻¹) z w =
      if z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im then
        2 * π * I * (((divB f c R u).toNat : ℂ) * h u) else 0 := by
    intro u hu
    split_ifs with hin
    · rw [rectInt_mul_inv_sub hU hsubU hh hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]; ring
    · by_cases huR : u ∈ Rect
      · exfalso
        rcases mem_rect_cases huR hzw1 hzw2 with h' | h' | h' | h' | h'
        · exact hin h'
        · exact (hnot u hu).1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.1 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.2 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
      · have hd : DifferentiableOn ℂ (fun s => h s * (s - u)⁻¹) Rect := by
          intro s hs
          have hsu : s - u ≠ 0 := sub_ne_zero.2 (fun h' => huR (h' ▸ hs))
          exact ((hh.differentiableAt (hU.mem_nhds (hsubU hs))).mul
            ((differentiableAt_id.sub_const u).inv hsu)).differentiableWithinAt
        have h0 : rectInt (fun s => h s * (s - u)⁻¹) z w = 0 :=
          Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s : ℂ => h s * (s - u)⁻¹) z w hd
        rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

end TernaryGoldbach.Explicit


