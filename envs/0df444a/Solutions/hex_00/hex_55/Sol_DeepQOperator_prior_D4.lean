-- Prove2me | solution 1 for DeepQOperator.prior_D4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:42:03.120718+00:00
-- url     : https://prove2.me/submissions/90217920-bc8c-4a75-972b-385a4ba94513

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_60.hex_1d.Def_DeepQOperator_ExactDesign
import Definitions.hex_78.hex_4b.Def_DeepQOperator_ScoreMatrix

open MeasureTheory Filter Topology Asymptotics

namespace Sol_DQ_D4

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

lemma fd_eq (r x : ℝ) : fd r x = cosSqScore r x * cosSqDensity r x := by
  rw [fd, dens_eq]; split_ifs
  · rw [score_mul_g]
  · simp

lemma dens_nonneg (r x : ℝ) (hr : 0 < r) : 0 ≤ cosSqDensity r x := by
  rw [dens_eq]; split_ifs
  · unfold g; positivity
  · exact le_rfl

lemma dens_ne_zero_iff {r x : ℝ} (hr : 0 < r) : cosSqDensity r x ≠ 0 ↔ |x| < r := by
  constructor
  · intro h
    rcases lt_trichotomy |x| r with h1 | h1 | h1
    · exact h1
    · exfalso; apply h
      rcases abs_eq hr.le |>.mp h1 with hx | hx <;> subst hx
      · exact dens_r hr
      · exact dens_negr hr
    · exfalso; apply h; rw [dens_eq, if_neg (not_le.mpr h1)]
  · intro h
    have hcos := cos_pos hr h
    rw [dens_eq, if_pos h.le]; unfold g; positivity

lemma int_eq_interval {F : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ x, r < |x| → F x = 0) :
    ∫ x, F x = ∫ x in (-r)..r, F x := by
  have hind : F = (Set.Icc (-r) r).indicator F := by
    funext x; rw [Set.indicator_apply]; split_ifs with hx
    · rfl
    · apply h; rw [Set.mem_Icc, ← abs_le] at hx; exact lt_of_not_ge hx
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  simp [hx]

lemma dens_out {r x : ℝ} (h : r < |x|) : cosSqDensity r x = 0 := by
  rw [dens_eq, if_neg (not_le.mpr h)]

lemma integral_f {r : ℝ} (hr : 0 < r) : ∫ x, cosSqDensity r x = 1 := by
  rw [int_eq_interval hr (fun x hx => dens_out hx), ← integral_g hr]
  apply intervalIntegral.integral_congr
  intro x hx; rw [dens_eq, if_pos (mem_of_uIcc hr hx)]

lemma integral_sf {r : ℝ} (hr : 0 < r) :
    ∫ x, cosSqScore r x * cosSqDensity r x = 0 := by
  rw [int_eq_interval hr (fun x hx => by rw [dens_out hx, mul_zero])]
  rw [intervalIntegral.integral_congr (g := gd r) (fun x hx => by
      rw [dens_eq, if_pos (mem_of_uIcc hr hx), score_mul_g])]
  rw [ftc (hasDerivAt_g r) (continuous_gd r), g_r hr, g_negr hr, sub_zero]

lemma integral_s2f {r : ℝ} (hr : 0 < r) :
    ∫ x, cosSqScore r x ^ 2 * cosSqDensity r x = Real.pi ^ 2 / r ^ 2 := by
  rw [int_eq_interval hr (fun x hx => by rw [dens_out hx, mul_zero]), integral_s2 hr]

lemma cont_f {r : ℝ} (hr : 0 < r) : Continuous (cosSqDensity r) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dens hr x).continuousAt

lemma integrable_zero_out {F : ℝ → ℝ} {r : ℝ} (hc : Continuous F) (h : ∀ x, r < |x| → F x = 0) :
    Integrable F := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) ?_)
  intro x hx; apply h; rw [Set.mem_Icc, ← abs_le] at hx; exact lt_of_not_ge hx

lemma integrable_f {r : ℝ} (hr : 0 < r) : Integrable (cosSqDensity r) :=
  integrable_zero_out (cont_f hr) (fun x hx => dens_out hx)

lemma integrable_s2f {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => cosSqScore r x ^ 2 * cosSqDensity r x) := by
  set h : ℝ → ℝ := fun x => (Real.pi / r) ^ 2 * (1 / r) * Real.sin (arg r x) ^ 2
  have hh : Continuous h := by unfold h arg; fun_prop
  have hint : Integrable ((Set.Icc (-r) r).indicator h) :=
    (hh.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hint.congr ?_
  filter_upwards [Measure.ae_ne volume r, Measure.ae_ne volume (-r)] with x h1 h2
  rw [Set.indicator_apply]
  split_ifs with hx
  · have hx' : |x| < r := by
      rw [Set.mem_Icc] at hx
      exact abs_lt.mpr ⟨lt_of_le_of_ne hx.1 (Ne.symm h2), lt_of_le_of_ne hx.2 h1⟩
    have hcos := cos_pos hr hx'
    rw [dens_eq, if_pos hx'.le, show cosSqScore r x = -(Real.pi / r) * Real.tan (arg r x) from rfl]
    simp only [h, g, Real.tan_eq_sin_div_cos]
    field_simp
  · rw [dens_out, mul_zero]
    rw [Set.mem_Icc, ← abs_le] at hx; exact lt_of_not_ge hx

/-! ## Product densities -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma hasFDerivAt_coord {r : ℝ} (hr : 0 < r) (c : ι) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ => cosSqDensity r (y c))
      (fd r (x c) • (ContinuousLinearMap.proj c : (ι → ℝ) →L[ℝ] ℝ)) x := by
  have h2 : HasFDerivAt (fun y : ι → ℝ => y c) (ContinuousLinearMap.proj c : (ι → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
  exact (hasDerivAt_dens hr (x c)).comp_hasFDerivAt x h2

lemma partial_eq (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) (x : ι → ℝ) (j : ι) :
    fderiv ℝ (productDensity rad) x (Pi.single j 1) =
      cosSqScore (rad j) (x j) * productDensity rad x := by
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (x := x)
    (g := fun c (y : ι → ℝ) => cosSqDensity (rad c) (y c))
    (fun c _ => hasFDerivAt_coord (hrad c) c x)
  have hfun : productDensity rad = fun y => ∏ c ∈ Finset.univ, cosSqDensity (rad c) (y c) := rfl
  rw [hfun, hd.fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
    rw [fd_eq, ← Finset.mul_prod_erase Finset.univ (fun c => cosSqDensity (rad c) (x c))
      (Finset.mem_univ j)]
    ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ j) h

omit [DecidableEq ι] in
lemma pd_nonneg (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) (x : ι → ℝ) : 0 ≤ productDensity rad x :=
  Finset.prod_nonneg fun c _ => dens_nonneg _ _ (hrad c)

lemma score_eq (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) (x : ι → ℝ) (j : ι) :
    scoreVec (productDensity rad) x j =
      if 0 < productDensity rad x then cosSqScore (rad j) (x j) else 0 := by
  unfold scoreVec
  split_ifs with h
  · rw [partial_eq rad hrad, mul_div_assoc, div_self h.ne', mul_one]
  · rfl

lemma ssρ (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) (x : ι → ℝ) (j k : ι) :
    scoreVec (productDensity rad) x j * scoreVec (productDensity rad) x k * productDensity rad x =
      ∏ c, ((if c = j then cosSqScore (rad c) (x c) else 1) *
        (if c = k then cosSqScore (rad c) (x c) else 1) * cosSqDensity (rad c) (x c)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ j (fun c => cosSqScore (rad c) (x c)),
    Finset.prod_ite_eq' Finset.univ k (fun c => cosSqScore (rad c) (x c))]
  simp only [Finset.mem_univ, if_true]
  rw [score_eq rad hrad, score_eq rad hrad]
  split_ifs with h
  · rfl
  · have : productDensity rad x = 0 := le_antisymm (not_lt.mp h) (pd_nonneg rad hrad x)
    rw [← productDensity, this]; ring

lemma fisher_eq (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) :
    fisherMatrix (productDensity rad) = Matrix.diagonal (fun c => Real.pi ^ 2 / rad c ^ 2) := by
  ext j k
  unfold fisherMatrix
  simp_rw [ssρ rad hrad]
  rw [integral_fintype_prod_volume_eq_prod
    (fun c (t : ℝ) => (if c = j then cosSqScore (rad c) t else 1) *
        (if c = k then cosSqScore (rad c) t else 1) * cosSqDensity (rad c) t)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ c ∈ Finset.univ.erase j, ∫ t, (if c = j then cosSqScore (rad c) t else 1) *
        (if c = k then cosSqScore (rad c) t else 1) * cosSqDensity (rad c) t =
      ∏ c ∈ Finset.univ.erase j, ∫ t, (if c = k then cosSqScore (rad c) t else 1) *
        cosSqDensity (rad c) t := by
    apply Finset.prod_congr rfl; intro c hc
    have hcj : c ≠ j := Finset.ne_of_mem_erase hc
    simp only [hcj, if_false, one_mul]
  rw [hrest]
  by_cases hjk : j = k
  · subst hjk
    have : ∏ c ∈ Finset.univ.erase j, ∫ t, (if c = j then cosSqScore (rad c) t else 1) *
        cosSqDensity (rad c) t = 1 := by
      apply Finset.prod_eq_one; intro c hc
      have hcj : c ≠ j := Finset.ne_of_mem_erase hc
      simp only [hcj, if_false, one_mul, integral_f (hrad c)]
    rw [this, mul_one, Matrix.diagonal_apply_eq]
    simp only [if_true]
    rw [← integral_s2f (hrad j)]; congr 1; funext t; ring
  · rw [Matrix.diagonal_apply_ne _ hjk]
    simp only [if_true, if_neg hjk, mul_one]
    rw [integral_sf (hrad j), zero_mul]

lemma finite_fisher (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) : FiniteFisher (productDensity rad) := by
  intro j
  have : (fun x => scoreVec (productDensity rad) x j ^ 2 * productDensity rad x) =
      fun x => ∏ c, ((if c = j then cosSqScore (rad c) (x c) else 1) *
        (if c = j then cosSqScore (rad c) (x c) else 1) * cosSqDensity (rad c) (x c)) := by
    funext x; rw [← ssρ rad hrad]; ring
  rw [this]
  refine Integrable.fintype_prod (f := fun c (t : ℝ) => (if c = j then cosSqScore (rad c) t else 1) *
        (if c = j then cosSqScore (rad c) t else 1) * cosSqDensity (rad c) t) (fun c => ?_)
  by_cases hc : c = j
  · simp only [hc, if_true]
    have := integrable_s2f (hrad j)
    refine this.congr (Eventually.of_forall fun t => ?_); simp only; ring
  · simp only [hc, if_false, one_mul]; exact integrable_f (hrad c)



omit [DecidableEq ι] in
lemma tsupport_eq (rad : ι → ℝ) (hrad : ∀ c, 0 < rad c) :
    tsupport (productDensity rad) = Set.univ.pi (fun c => Set.Icc (-rad c) (rad c)) := by
  have hs : Function.support (productDensity rad) = Set.univ.pi (fun c => Set.Ioo (-rad c) (rad c)) := by
    ext x
    simp only [Function.mem_support, productDensity, Finset.prod_ne_zero_iff, Finset.mem_univ,
      true_implies, Set.mem_pi, Set.mem_univ, Set.mem_Ioo]
    refine forall_congr' fun c => ?_
    rw [dens_ne_zero_iff (hrad c), abs_lt]
  rw [tsupport, hs, closure_pi_set]
  congr 1; funext c
  exact closure_Ioo (by linarith [hrad c])


/-! ## Walsh facts -/

noncomputable def W (r i v : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range r).filter (fun k => (i.testBit k && v.testBit k) = true)).card

lemma walsh_eq (r i : ℕ) (v : Fin (2 ^ r)) : walsh r i v = W r i v := rfl

lemma W_sq (r i v : ℕ) : W r i v * W r i v = 1 := by
  unfold W; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma W_succ (r i v : ℕ) :
    W (r + 1) i v = W r i v * (if (i.testBit r && v.testBit r) = true then -1 else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
  · simp

lemma W_low (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i v = W r i v := by
  rw [W_succ, Nat.testBit_eq_false_of_lt hv]; simp

lemma W_high (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i (2 ^ r + v) = W r i v * (if i.testBit r = true then -1 else 1) := by
  rw [W_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hv]
  congr 1
  · unfold W
    congr 2
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.testBit_two_pow_add_gt hk]
  · simp

lemma sum_W (r i j : ℕ) :
    ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v =
      if (∀ k < r, i.testBit k = j.testBit k) then (2 ^ r : ℝ) else 0 := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i v * W (r + 1) j v
        = ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v := by
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_low _ _ _ hv, W_low _ _ _ hv]
    have h2 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i (2 ^ r + v) * W (r + 1) j (2 ^ r + v)
        = (∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v) *
          ((if i.testBit r = true then -1 else 1) * (if j.testBit r = true then -1 else 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_high _ _ _ hv, W_high _ _ _ hv]; ring
    rw [h1, h2, ih]
    have key : (∀ k < r + 1, i.testBit k = j.testBit k) ↔
        ((∀ k < r, i.testBit k = j.testBit k) ∧ i.testBit r = j.testBit r) := by
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact h k hk
        · subst hk; exact h'
    by_cases hA : ∀ k < r, i.testBit k = j.testBit k
    · by_cases hB : i.testBit r = j.testBit r
      · rw [if_pos hA, if_pos (key.mpr ⟨hA, hB⟩), hB]; split_ifs <;> ring
      · rw [if_pos hA, if_neg (fun h => hB (key.mp h).2)]
        cases hi : i.testBit r <;> cases hj : j.testBit r <;> simp_all
    · rw [if_neg hA, if_neg (fun h => hA (key.mp h).1)]; ring

lemma exists_bit_ne (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ¬ ∀ k < r, i.testBit k = j.testBit k := by
  intro h
  apply hij
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · exact h k hk
  · have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem orth (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0 := by
  simp only [walsh_eq]
  rw [Fin.sum_univ_eq_sum_range (fun v => W r i v * W r j v), sum_W,
    if_neg (exists_bit_ne r i j hi hj hij)]

theorem norm_sq (r i : ℕ) : ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ) := by
  simp only [walsh_eq, W_sq]; simp

lemma orth_fin (m : ℕ) (i j : Fin m) :
    ∑ v : Addr m, walsh (rr m) j v * walsh (rr m) i v = if j = i then (nn m : ℝ) else 0 := by
  have hm : m ≤ 2 ^ rr m := Nat.le_pow_clog (by norm_num) m
  split_ifs with h
  · subst h; rw [norm_sq]; simp
  · exact orth _ _ _ (by omega) (by omega) (fun e => h (Fin.ext e))

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

/-! ## Swept points -/

lemma err_bound (m : ℕ) (j : Fin m) (y : Coord m → ℝ) (hy : ∀ v, |y (Sum.inl v)| ≤ 1 / 8) :
    |(∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v)) / (2 * (nn m : ℝ))| ≤ 1 / 16 := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ)), div_le_iff₀ (by positivity)]
  calc |∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v)|
      ≤ ∑ v : Addr m, |walsh (rr m) j v * y (Sum.inl v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Addr m, (1 / 8 : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul, walsh_abs, one_mul]; exact hy v
    _ = 1 / 16 * (2 * (nn m : ℝ)) := by simp; ring

lemma b_formula (m : ℕ) (i j : Fin m) (y : Coord m → ℝ) (t : ℝ) (θ : Coord m → ℝ)
    (hθ : θ = Sum.elim (fun v => 3 / 4 * walsh (rr m) i v) (fun _ => 1 / 2) + y -
          t • (fun c : Coord m => if c = Sum.inr i then (1 : ℝ) else 0)) :
    bScore m j θ = (if j = i then 3 / 8 else 0) +
      (∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v)) / (2 * (nn m : ℝ)) := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  subst hθ
  unfold bScore
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, reduceCtorEq,
    if_false, mul_zero, sub_zero]
  have : ∑ v : Addr m, walsh (rr m) j v * (3 / 4 * walsh (rr m) i v + y (Sum.inl v)) =
      3 / 4 * (∑ v : Addr m, walsh (rr m) j v * walsh (rr m) i v) +
        ∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [this, orth_fin, add_div]
  congr 1
  split_ifs <;> field_simp <;> ring

lemma swept (m : ℕ) (γ : ℝ) (i : Fin m) (y : Coord m → ℝ) (t : ℝ) (θ : Coord m → ℝ)
    (hya : ∀ v, |y (Sum.inl v)| ≤ 1 / 8) (hyb : ∀ j, |y (Sum.inr j)| ≤ 1 / 4)
    (ht : t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4))
    (hθ : θ = Sum.elim (fun v => 3 / 4 * walsh (rr m) i v) (fun _ => 1 / 2) + y -
          t • (fun c : Coord m => if c = Sum.inr i then (1 : ℝ) else 0)) :
    θ ∈ Pcb m ∧ 5 / 16 ≤ bScore m i θ ∧ (∀ j ≠ i, bScore m j θ ≤ 1 / 16) ∧
      1 / 4 < bScore m i θ ∧ (∀ j ≠ i, bScore m j θ + θ (Sum.inr j) / 16 ≤ 1 / 8) ∧
      rowA m θ = bScore m i θ + θ (Sum.inr i) / 16 ∧ rowB m θ = bScore m i θ ∧
      contrast m γ θ = γ / 16 * (y (Sum.inr i) - t) := by
  have hb : ∀ j, bScore m j θ = (if j = i then 3 / 8 else 0) +
      (∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v)) / (2 * (nn m : ℝ)) :=
    fun j => b_formula m i j y t θ hθ
  have he : ∀ j : Fin m, |(∑ v : Addr m, walsh (rr m) j v * y (Sum.inl v)) / (2 * (nn m : ℝ))| ≤ 1 / 16 :=
    fun j => err_bound m j y hya
  have hθa : ∀ v, θ (Sum.inl v) = 3 / 4 * walsh (rr m) i v + y (Sum.inl v) := by
    intro v; rw [hθ]; simp
  have hθb : ∀ j, θ (Sum.inr j) = 1 / 2 + y (Sum.inr j) - (if j = i then t else 0) := by
    intro j; rw [hθ]; by_cases h : j = i <;> simp [h]
  obtain ⟨ht1, ht2⟩ := ht
  have hbi : 5 / 16 ≤ bScore m i θ := by
    rw [hb, if_pos rfl]; linarith [(abs_le.mp (he i)).1]
  have hbj : ∀ j ≠ i, bScore m j θ ≤ 1 / 16 := by
    intro j hj; rw [hb, if_neg hj]; linarith [(abs_le.mp (he j)).2]
  have hzj : ∀ j ≠ i, θ (Sum.inr j) ≤ 3 / 4 := by
    intro j hj; rw [hθb, if_neg hj]; linarith [(abs_le.mp (hyb j)).2]
  have hzi : 0 ≤ θ (Sum.inr i) := by
    rw [hθb, if_pos rfl]; linarith [(abs_le.mp (hyb i)).1]
  have hAj : ∀ j ≠ i, bScore m j θ + θ (Sum.inr j) / 16 ≤ 1 / 8 := by
    intro j hj; linarith [hbj j hj, hzj j hj]
  have hA : rowA m θ = bScore m i θ + θ (Sum.inr i) / 16 := by
    unfold rowA rowAOn
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨by linarith, fun j _ => ?_⟩
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · linarith [hAj j hj]
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  have hB : rowB m θ = bScore m i θ := by
    unfold rowB rowBOn
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨by linarith, fun j _ => ?_⟩
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · linarith [hbj j hj]
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  refine ⟨⟨fun v => ?_, fun j => ?_⟩, hbi, hbj, by linarith, hAj, hA, hB, ?_⟩
  · rw [hθa]
    have hw := walsh_abs (rr m) i v
    have hy := abs_le.mp (hya v)
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hw with h | h <;> rw [h] <;>
      constructor <;> linarith [hy.1, hy.2]
  · rw [hθb]
    have hy := abs_le.mp (hyb j)
    split_ifs <;> constructor <;> linarith [hy.1, hy.2]
  · have hcon : contrast m γ θ = γ * (rowA m θ - rowB m θ) - γ / 32 := by
      simp [contrast, tPlus, tMinus, bellmanScore, rows, Fin.sum_univ_three]; ring
    rw [hcon, hA, hB, hθb, if_pos rfl]; ring

/-! ## The boundary matrix -/

lemma sqrt_unique {n : Type} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (hS : S.PosDef)
    (e t : n → ℝ) (ht : ∀ a, 0 < t a) (hte : ∀ a, t a * t a = e a)
    (hblock : ∀ a b, e a = e b → t a = t b)
    (hSS : S * S = Matrix.diagonal e) : S = Matrix.diagonal t := by
  have hcomm : S * Matrix.diagonal e = Matrix.diagonal e * S := by
    rw [← hSS, Matrix.mul_assoc]
  have hcommT : S * Matrix.diagonal t = Matrix.diagonal t * S := by
    ext a b
    have := congrFun (congrFun hcomm a) b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : e a = e b
    · rw [hblock a b hab]; ring
    · have : S a b = 0 := by
        by_contra hne
        exact hab (mul_left_cancel₀ hne (by rw [this]; ring))
      rw [this]; ring
  have hTT : Matrix.diagonal t * Matrix.diagonal t = Matrix.diagonal e := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext a; exact hte a
  have hT : (Matrix.diagonal t).PosDef := Matrix.posDef_diagonal_iff.mpr ht
  have hU : IsUnit (S + Matrix.diagonal t) := (hS.add hT).isUnit
  have h0 : (S - Matrix.diagonal t) * (S + Matrix.diagonal t) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hSS, hcommT, hTT]; abel
  exact sub_eq_zero.mp ((hU.mul_left_eq_zero).mp h0)

end Sol_DQ_D4

open MeasureTheory Matrix DeepQOperator Sol_DQ_D4 in
theorem solution (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    tsupport (productDensity (Sum.elim (fun _ : Addr m => (1 / 8 : ℝ)) (fun _ : Fin m => 1 / 4))) =
      {y | (∀ v, |y (Sum.inl v)| ≤ 1 / 8) ∧ ∀ j, |y (Sum.inr j)| ≤ 1 / 4} ∧
    (∀ (i : Fin m) (y : Coord m → ℝ) (t : ℝ) (θ : Coord m → ℝ),
      (∀ v, |y (Sum.inl v)| ≤ 1 / 8) → (∀ j, |y (Sum.inr j)| ≤ 1 / 4) →
      t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) →
      θ = Sum.elim (fun v => 3 / 4 * walsh (rr m) i v) (fun _ => 1 / 2) + y -
          t • (fun c : Coord m => if c = Sum.inr i then (1 : ℝ) else 0) →
      θ ∈ Pcb m ∧ 5 / 16 ≤ bScore m i θ ∧ (∀ j ≠ i, bScore m j θ ≤ 1 / 16) ∧
      1 / 4 < bScore m i θ ∧ (∀ j ≠ i, bScore m j θ + θ (Sum.inr j) / 16 ≤ 1 / 8) ∧
      rowA m θ = bScore m i θ + θ (Sum.inr i) / 16 ∧ rowB m θ = bScore m i θ ∧
      contrast m γ θ = γ / 16 * (y (Sum.inr i) - t)) ∧
    FiniteFisher (productDensity (Sum.elim (fun _ : Addr m => (1 / 8 : ℝ)) (fun _ : Fin m => 1 / 4))) ∧
    fisherMatrix (productDensity (Sum.elim (fun _ : Addr m => (1 / 8 : ℝ)) (fun _ : Fin m => 1 / 4))) =
      Matrix.diagonal (Sum.elim (fun _ => 64 * Real.pi ^ 2) (fun _ => 16 * Real.pi ^ 2)) ∧
    (∀ S : Matrix (Coord m) (Coord m) ℝ, S.PosDef →
      S * S = (fisherMatrix
        (productDensity (Sum.elim (fun _ : Addr m => (1 / 8 : ℝ)) (fun _ : Fin m => 1 / 4))))⁻¹ →
      boundaryMatrix S (fun _ : Fin m => 1 / (m : ℝ)) (fun _ => γ / 16) (fun _ => 1 / 4)
          (fun i c => if c = Sum.inr i then 1 else 0) =
        Matrix.diagonal (Sum.elim (fun _ => 0) (fun _ => γ / (256 * Real.pi ^ 2 * m)))) := by
  set rad : Coord m → ℝ := Sum.elim (fun _ : Addr m => (1 / 8 : ℝ)) (fun _ : Fin m => 1 / 4)
    with hrad_def
  have hrad : ∀ c, 0 < rad c := by
    intro c; cases c <;> simp [rad]
  have hpi := Real.pi_pos
  have hF : fisherMatrix (productDensity rad) =
      Matrix.diagonal (Sum.elim (fun _ => 64 * Real.pi ^ 2) (fun _ => 16 * Real.pi ^ 2)) := by
    rw [fisher_eq rad hrad]
    congr 1; funext c; cases c <;> simp [rad] <;> field_simp <;> ring
  refine ⟨?_, fun i y t θ hya hyb ht hθ => swept m γ i y t θ hya hyb ht hθ,
    finite_fisher rad hrad, hF, ?_⟩
  · rw [tsupport_eq rad hrad]
    ext y
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun v => abs_le.mpr (by simpa [rad] using h (Sum.inl v)),
        fun j => abs_le.mpr (by simpa [rad] using h (Sum.inr j))⟩
    · rintro ⟨h1, h2⟩ c
      cases c with
      | inl v => simpa [rad] using abs_le.mp (h1 v)
      | inr j => simpa [rad] using abs_le.mp (h2 j)
  · intro S hS hSS
    set t : Coord m → ℝ := Sum.elim (fun _ => 1 / (8 * Real.pi)) (fun _ => 1 / (4 * Real.pi))
    set e : Coord m → ℝ := Sum.elim (fun _ => 1 / (64 * Real.pi ^ 2)) (fun _ => 1 / (16 * Real.pi ^ 2))
    have hinv : (fisherMatrix (productDensity rad))⁻¹ = Matrix.diagonal e := by
      rw [hF]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext c
      cases c <;> simp [e] <;> field_simp
    have hSt : S = Matrix.diagonal t := by
      refine sqrt_unique S hS e t ?_ ?_ ?_ (hSS.trans hinv)
      · intro c; cases c <;> simp [t] <;> positivity
      · intro c; cases c <;> simp [t, e] <;> field_simp <;> ring
      · intro a b hab
        cases a <;> cases b
        · rfl
        · exfalso; simp [e] at hab
        · exfalso; simp [e] at hab
        · rfl
    rw [hSt]
    unfold boundaryMatrix
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    cases a with
    | inl v =>
      cases b <;> simp [t, Matrix.diagonal_apply]
    | inr i =>
      cases b with
      | inl w => simp [t]
      | inr j =>
        by_cases hij : i = j
        · subst hij
          simp [t]
          field_simp; ring
        · simp [t, hij]
