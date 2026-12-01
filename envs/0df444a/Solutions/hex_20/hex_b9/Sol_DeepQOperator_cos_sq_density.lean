-- Prove2me | solution 1 for DeepQOperator.cos_sq_density
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:50:12.194771+00:00
-- url     : https://prove2.me/submissions/ee80c801-fae0-4a87-a9be-01a4deecc4b4

import Mathlib
import Definitions.hex_78.hex_4b.Def_DeepQOperator_ScoreMatrix

open MeasureTheory Filter Topology Asymptotics

namespace Sol_DQ

open DeepQOperator

noncomputable def arg (r x : ℝ) : ℝ := Real.pi * x / (2 * r)
noncomputable def g (r x : ℝ) : ℝ := (1 / r) * Real.cos (arg r x) ^ 2
noncomputable def gd (r x : ℝ) : ℝ :=
  (1 / r) * (2 * Real.cos (arg r x) * (-Real.sin (arg r x) * (Real.pi / (2 * r))))
noncomputable def fd (r x : ℝ) : ℝ := if |x| ≤ r then gd r x else 0
noncomputable def S (r x : ℝ) : ℝ := Real.sin (arg r x) * Real.cos (arg r x)

lemma dens_eq (r x : ℝ) : cosSqDensity r x = if |x| ≤ r then g r x else 0 := rfl

lemma hasDerivAt_arg (r x : ℝ) : HasDerivAt (arg r) (Real.pi / (2 * r)) x := by
  have := ((hasDerivAt_id x).const_mul Real.pi).div_const (2 * r)
  simp only [id, mul_one] at this
  exact this

lemma hasDerivAt_g (r x : ℝ) : HasDerivAt (g r) (gd r x) x := by
  have h1 : HasDerivAt (fun y => Real.cos (arg r y)) _ x := (hasDerivAt_arg r x).cos
  have h2 : HasDerivAt (fun y => 1 / r * Real.cos (arg r y) ^ 2) _ x := (h1.pow 2).const_mul (1 / r)
  exact h2.congr_deriv (by simp [gd])

lemma hasDerivAt_S (r x : ℝ) : HasDerivAt (S r)
    ((Real.pi / (2 * r)) * (Real.cos (arg r x) ^ 2 - Real.sin (arg r x) ^ 2)) x := by
  have h1 : HasDerivAt (fun y => Real.sin (arg r y)) _ x := (hasDerivAt_arg r x).sin
  have h2 : HasDerivAt (fun y => Real.cos (arg r y)) _ x := (hasDerivAt_arg r x).cos
  have h : HasDerivAt (fun y => Real.sin (arg r y) * Real.cos (arg r y)) _ x := h1.mul h2
  exact h.congr_deriv (by ring)

lemma cos_r {r : ℝ} (hr : 0 < r) : Real.cos (arg r r) = 0 := by
  rw [arg, show Real.pi * r / (2 * r) = Real.pi / 2 by field_simp]; exact Real.cos_pi_div_two

lemma cos_negr {r : ℝ} (hr : 0 < r) : Real.cos (arg r (-r)) = 0 := by
  rw [arg, show Real.pi * (-r) / (2 * r) = -(Real.pi / 2) by field_simp, Real.cos_neg]
  exact Real.cos_pi_div_two

lemma g_r {r : ℝ} (hr : 0 < r) : g r r = 0 := by simp [g, cos_r hr]
lemma g_negr {r : ℝ} (hr : 0 < r) : g r (-r) = 0 := by simp [g, cos_negr hr]
lemma S_r {r : ℝ} (hr : 0 < r) : S r r = 0 := by simp [S, cos_r hr]
lemma S_negr {r : ℝ} (hr : 0 < r) : S r (-r) = 0 := by simp [S, cos_negr hr]

lemma dens_r {r : ℝ} (hr : 0 < r) : cosSqDensity r r = 0 := by
  rw [dens_eq]; simp [abs_of_pos hr, g_r hr]
lemma dens_negr {r : ℝ} (hr : 0 < r) : cosSqDensity r (-r) = 0 := by
  rw [dens_eq]; simp [abs_of_pos hr, g_negr hr]

lemma abs_dens_le_g (r x : ℝ) (_hr : 0 < r) : |cosSqDensity r x| ≤ |g r x| := by
  rw [dens_eq]; split_ifs <;> simp

lemma abs_g_le {r : ℝ} (hr : 0 < r) (y : ℝ) (c : ℝ) (hc : |Real.cos (arg r y)| ≤ c) :
    |g r y| ≤ (1 / r) * c ^ 2 := by
  rw [g, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / r), abs_pow]
  gcongr

lemma cos_bound_r {r : ℝ} (hr : 0 < r) (y : ℝ) :
    |Real.cos (arg r y)| ≤ (Real.pi / (2 * r)) * |y - r| := by
  rw [← Real.sin_pi_div_two_sub]
  have : Real.pi / 2 - arg r y = (Real.pi / (2 * r)) * (r - y) := by
    rw [arg]; field_simp
  rw [this]
  refine (Real.abs_sin_le_abs).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / (2 * r)), abs_sub_comm]

lemma cos_bound_negr {r : ℝ} (hr : 0 < r) (y : ℝ) :
    |Real.cos (arg r y)| ≤ (Real.pi / (2 * r)) * |y - (-r)| := by
  rw [← Real.sin_add_pi_div_two]
  have : arg r y + Real.pi / 2 = (Real.pi / (2 * r)) * (y - (-r)) := by
    rw [arg]; field_simp; ring
  rw [this]
  refine (Real.abs_sin_le_abs).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / (2 * r))]

lemma hasDerivAt_zero_of_bound {f : ℝ → ℝ} {x0 C : ℝ} (h0 : f x0 = 0)
    (hb : ∀ y, |f y| ≤ C * (y - x0) ^ 2) : HasDerivAt f 0 x0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h => f (x0 + h) - f x0 - h • (0:ℝ)) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    simp only [h0, smul_zero, sub_zero, Real.norm_eq_abs]
    have := hb (x0 + h)
    rw [show x0 + h - x0 = h by ring] at this
    rw [abs_of_nonneg (sq_nonneg h)]; exact this
  exact hO.trans_isLittleO (isLittleO_pow_id (by norm_num))

lemma hasDerivAt_dens {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (cosSqDensity r) (fd r x) x := by
  rcases lt_trichotomy |x| r with h | h | h
  · have hev : cosSqDensity r =ᶠ[𝓝 x] g r := by
      have : ∀ᶠ y in 𝓝 x, |y| < r :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const h
      filter_upwards [this] with y hy
      rw [dens_eq, if_pos hy.le]
    rw [fd, if_pos h.le]
    exact (hasDerivAt_g r x).congr_of_eventuallyEq hev
  · have hfd : fd r x = 0 := by
      rw [fd, if_pos h.le]
      rcases abs_eq hr.le |>.mp h with hx | hx <;> subst hx <;>
        simp [gd, cos_r hr, cos_negr hr]
    rw [hfd]
    rcases abs_eq hr.le |>.mp h with hx | hx <;> subst hx
    · refine hasDerivAt_zero_of_bound (dens_r hr) (C := (1 / x) * (Real.pi / (2 * x)) ^ 2)
        (fun y => ?_)
      refine (abs_dens_le_g x y hr).trans ((abs_g_le hr y _ (cos_bound_r hr y)).trans (le_of_eq ?_))
      rw [mul_pow, sq_abs]; ring
    · have hr' : 0 < r := by linarith
      refine hasDerivAt_zero_of_bound (dens_negr hr) (C := (1 / r) * (Real.pi / (2 * r)) ^ 2)
        (fun y => ?_)
      refine (abs_dens_le_g r y hr).trans ((abs_g_le hr y _ (cos_bound_negr hr y)).trans (le_of_eq ?_))
      rw [mul_pow, sq_abs]; ring
  · have hev : cosSqDensity r =ᶠ[𝓝 x] fun _ => 0 := by
      have : ∀ᶠ y in 𝓝 x, r < |y| :=
        continuousAt_const.eventually_lt continuous_abs.continuousAt h
      filter_upwards [this] with y hy
      rw [dens_eq, if_neg (not_le.mpr hy)]
    rw [fd, if_neg (not_le.mpr h)]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev

lemma continuous_gd (r : ℝ) : Continuous (gd r) := by
  unfold gd arg; fun_prop

lemma continuous_fd {r : ℝ} (hr : 0 < r) : Continuous (fd r) := by
  unfold fd
  refine Continuous.if_le (continuous_gd r) continuous_const continuous_abs continuous_const ?_
  intro x h
  rcases abs_eq hr.le |>.mp h with hx | hx <;> subst hx <;> simp [gd, cos_r hr, cos_negr hr]

lemma mem_of_uIcc {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.uIcc (-r) r) : |x| ≤ r := by
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact abs_le.mpr hx

lemma ftc {F F' : ℝ → ℝ} {r : ℝ} (hd : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F') :
    ∫ x in (-r)..r, F' x = F r - F (-r) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)

lemma sin_sq_eq (t : ℝ) : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
  rw [← Real.sin_sq_add_cos_sq t]; ring

lemma hasDerivAt_G {r : ℝ} (hr : 0 < r) : ∀ x, HasDerivAt (fun x => (1 / r) * (x / 2 + S r x / (2 * (Real.pi / (2 * r)))))
      (g r x) x := by
    intro x
    have h0 : HasDerivAt (fun y : ℝ => y / 2) _ x := (hasDerivAt_id x).div_const 2
    have h : HasDerivAt (fun x => (1 / r) * (x / 2 + S r x / (2 * (Real.pi / (2 * r))))) _ x :=
      (h0.add ((hasDerivAt_S r x).div_const (2 * (Real.pi / (2 * r))))).const_mul (1 / r)
    refine h.congr_deriv ?_
    have hpi := Real.pi_pos
    simp only [g]
    rw [sin_sq_eq]; field_simp; ring

lemma integral_g {r : ℝ} (hr : 0 < r) : ∫ x in (-r)..r, g r x = 1 := by
  have hd := hasDerivAt_G hr
  have hc : Continuous (g r) := by unfold g arg; fun_prop
  rw [ftc hd hc]; simp only [S_r hr, S_negr hr]; field_simp; ring

lemma score_mul_g (r x : ℝ) : cosSqScore r x * g r x = gd r x := by
  by_cases hc : Real.cos (arg r x) = 0
  · rw [show cosSqScore r x = -(Real.pi / r) * Real.tan (arg r x) from rfl]
    simp [g, gd, Real.tan_eq_sin_div_cos, hc]
  · rw [show cosSqScore r x = -(Real.pi / r) * Real.tan (arg r x) from rfl]
    simp only [g, gd, Real.tan_eq_sin_div_cos]
    field_simp

lemma fd_r {r : ℝ} (hr : 0 < r) : fd r r = 0 := by
  rw [fd, if_pos (by rw [abs_of_pos hr])]; simp [gd, cos_r hr]
lemma fd_negr {r : ℝ} (hr : 0 < r) : fd r (-r) = 0 := by
  rw [fd, if_pos (by rw [abs_neg, abs_of_pos hr])]; simp [gd, cos_negr hr]

lemma cos_pos {r x : ℝ} (hr : 0 < r) (hx : |x| < r) : 0 < Real.cos (arg r x) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have hpi := Real.pi_pos
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · rw [arg, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [arg, div_lt_iff₀ (by positivity)]; nlinarith

lemma integral_s2 {r : ℝ} (hr : 0 < r) :
    ∫ x in (-r)..r, cosSqScore r x ^ 2 * cosSqDensity r x = Real.pi ^ 2 / r ^ 2 := by
  set c := Real.pi / (2 * r) with hcdef
  have hcpos : 0 < c := by positivity
  rw [intervalIntegral.integral_congr_ae (g := fun x => 4 * c ^ 2 / r * Real.sin (arg r x) ^ 2)]
  · have hd : ∀ x, HasDerivAt (fun x => 4 * c ^ 2 / r * (x / 2 - S r x / (2 * c)))
        (4 * c ^ 2 / r * Real.sin (arg r x) ^ 2) x := by
      intro x
      have h0 : HasDerivAt (fun y : ℝ => y / 2) _ x := (hasDerivAt_id x).div_const 2
      have h : HasDerivAt (fun x => 4 * c ^ 2 / r * (x / 2 - S r x / (2 * c))) _ x :=
        (h0.sub ((hasDerivAt_S r x).div_const (2 * c))).const_mul (4 * c ^ 2 / r)
      refine h.congr_deriv ?_
      rw [← hcdef, sin_sq_eq]; field_simp; ring
    have hc : Continuous fun x => 4 * c ^ 2 / r * Real.sin (arg r x) ^ 2 := by
      unfold arg; fun_prop
    rw [ftc hd hc]; simp only [S_r hr, S_negr hr]; rw [hcdef]; field_simp; ring
  · filter_upwards [Measure.ae_ne volume r] with x hxr hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx' : |x| < r := abs_lt.mpr ⟨hx.1, lt_of_le_of_ne hx.2 hxr⟩
    have hcos := cos_pos hr hx'
    rw [dens_eq, if_pos hx'.le,
      show cosSqScore r x = -(Real.pi / r) * Real.tan (arg r x) from rfl]
    simp only [g, Real.tan_eq_sin_div_cos, hcdef]
    field_simp; ring

lemma integral_xs {r : ℝ} (hr : 0 < r) :
    ∫ x in (-r)..r, x * cosSqScore r x * cosSqDensity r x = -1 := by
  rw [intervalIntegral.integral_congr (g := fun x => x * gd r x) (fun x hx => by
    simp only; rw [dens_eq, if_pos (mem_of_uIcc hr hx), mul_assoc, score_mul_g])]
  have hd : ∀ x, HasDerivAt (fun x => x * g r x -
      (1 / r) * (x / 2 + S r x / (2 * (Real.pi / (2 * r))))) (x * gd r x) x := by
    intro x
    have h := ((hasDerivAt_id x).mul (hasDerivAt_g r x)).sub (hasDerivAt_G hr x)
    refine h.congr_deriv ?_
    simp only [id]; ring
  have hc : Continuous fun x => x * gd r x := continuous_id.mul (continuous_gd r)
  rw [ftc hd hc]; simp only [S_r hr, S_negr hr, g_r hr, g_negr hr]; field_simp; ring

end Sol_DQ

open Sol_DQ in
theorem solution (r : ℝ) (hr : 0 < r) :
    (∀ x, 0 ≤ DeepQOperator.cosSqDensity r x) ∧ ∫ x, DeepQOperator.cosSqDensity r x = 1 ∧
    DeepQOperator.cosSqDensity r r = 0 ∧ DeepQOperator.cosSqDensity r (-r) = 0 ∧
    deriv (DeepQOperator.cosSqDensity r) r = 0 ∧ deriv (DeepQOperator.cosSqDensity r) (-r) = 0 ∧
    ContDiff ℝ 1 (DeepQOperator.cosSqDensity r) ∧ HasCompactSupport (DeepQOperator.cosSqDensity r) ∧
    (∀ x, |x| < r → 0 < DeepQOperator.cosSqDensity r x ∧
      deriv (DeepQOperator.cosSqDensity r) x / DeepQOperator.cosSqDensity r x =
        DeepQOperator.cosSqScore r x) ∧
    ∫ x in (-r)..r, DeepQOperator.cosSqScore r x * DeepQOperator.cosSqDensity r x = 0 ∧
    ∫ x in (-r)..r, DeepQOperator.cosSqScore r x ^ 2 * DeepQOperator.cosSqDensity r x =
      Real.pi ^ 2 / r ^ 2 ∧
    ∫ x in (-r)..r, x * DeepQOperator.cosSqScore r x * DeepQOperator.cosSqDensity r x = -1 := by
  refine ⟨fun x => ?_, ?_, dens_r hr, dens_negr hr, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_,
    integral_s2 hr, integral_xs hr⟩
  · rw [dens_eq]; split_ifs
    · unfold g; positivity
    · exact le_rfl
  · have hind : DeepQOperator.cosSqDensity r = (Set.Icc (-r) r).indicator (g r) := by
      funext x; rw [dens_eq, Set.indicator_apply]; simp only [Set.mem_Icc, abs_le]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_g hr]
  · rw [(hasDerivAt_dens hr r).deriv, fd_r hr]
  · rw [(hasDerivAt_dens hr (-r)).deriv, fd_negr hr]
  · refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_dens hr x).differentiableAt, ?_⟩
    rw [show deriv (DeepQOperator.cosSqDensity r) = fd r from
      funext fun x => (hasDerivAt_dens hr x).deriv]
    exact continuous_fd hr
  · refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) (fun x hx => ?_)
    rw [dens_eq, if_neg]
    rwa [abs_le, ← Set.mem_Icc]
  · have hcos := cos_pos hr hx
    have hpos : 0 < DeepQOperator.cosSqDensity r x := by
      rw [dens_eq, if_pos hx.le]; unfold g; positivity
    refine ⟨hpos, ?_⟩
    rw [(hasDerivAt_dens hr x).deriv, div_eq_iff hpos.ne', fd, if_pos hx.le, dens_eq,
      if_pos hx.le, score_mul_g]
  · rw [intervalIntegral.integral_congr (g := gd r) (fun x hx => by
      rw [dens_eq, if_pos (mem_of_uIcc hr hx), score_mul_g])]
    rw [ftc (hasDerivAt_g r) (continuous_gd r), g_r hr, g_negr hr, sub_zero]
