-- Prove2me | Definitions.hex_eb.hex_46.Def_Roberts1997_RWM_LibB2
-- name    : Roberts1997_RWM_LibB2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:04:09.60302+00:00
-- url     : https://prove2.me/theorems/eb4675e3-95b8-5ca5-9805-1b95cda894eb
-- title:
--   Library: Gaussian computations for 1 ∧ e^y
-- statement:
--   Library of proved one-dimensional Gaussian computations for the proof of Theorem 1.1 of Roberts–Gelman–Gilks (1997). With $g(y)=1\wedge e^y$, $g'(y)=e^y\mathbf 1\{y<0\}$, $Z\sim N(0,1)$ and $\Phi$ the standard normal distribution function:
--
--   1. $|g(x)-g(y)|\le|x-y|$ (Proposition 2.2) and Stein's identity $\mathbb E[Zg(sZ+w)]=s\,\mathbb E[g'(sZ+w)]$.
--   2. $(\mu,v)\mapsto\mathbb E[g(N(\mu,v))]$ is continuous on $v>0$ and
--   $$\mathbb E\bigl[g(N(-v/2,v))\bigr]=2\Phi(-\sqrt v/2)$$
--   (from Proposition 2.4); $P(N(\mu,v)\ge0)=\Phi(\mu/\sqrt v)$; $\Phi$ is continuous; $N(\mu,v)$ gives an interval of length $\delta$ mass at most $\delta/\sqrt v$.
--   3. A linear combination $\sum_ic_i\xi_i$ of i.i.d. standard normals is $N(0,\sum_ic_i^2)$; $\mathbb E|\sum_id_i(\xi_i^2-1)|\le\sqrt{2\sum_id_i^2}$; absolute moments of $Z$.
--
--   **Formalization Note** Helpers are in `Roberts1997.RWM.B2`; imports the proved platform theorem `Roberts1997.RWM.expect_min_one_exp_gaussian`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics
import Theorems.hex_99.hex_f9.Thm_Roberts1997_RWM_expect_min_one_exp_gaussian



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.B2

theorem gmin_eq_exp_min (y : ℝ) : gmin y = Real.exp (min 0 y) := by
  unfold gmin
  rcases le_total y 0 with h | h
  · rw [min_eq_right h, min_eq_right (Real.exp_le_one_iff.2 h)]
  · rw [min_eq_left h, Real.exp_zero, min_eq_left (Real.one_le_exp h)]

theorem exp_lip_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 := Real.add_one_le_exp (a - b)
  have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.2 hb
  have h4 : 0 < Real.exp b := Real.exp_pos b
  have h5 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 hab
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  nlinarith

theorem gmin_lip (x y : ℝ) : |gmin x - gmin y| ≤ |x - y| := by
  rw [gmin_eq_exp_min, gmin_eq_exp_min]
  refine (exp_lip_nonpos (min_le_left _ _) (min_le_left _ _)).trans ?_
  have := abs_min_sub_min_le_max (0:ℝ) x 0 y
  simpa using this

theorem gmin_mem (y : ℝ) : 0 ≤ gmin y ∧ gmin y ≤ 1 := by
  unfold gmin
  exact ⟨le_min zero_le_one (Real.exp_pos y).le, min_le_left _ _⟩

theorem gder_eq (y : ℝ) : gder y = gmin y - if 0 ≤ y then 1 else 0 := by
  unfold gder gmin
  by_cases h : y < 0
  · rw [if_pos h, if_neg (not_le.2 h), min_eq_right (Real.exp_le_one_iff.2 h.le)]; ring
  · push Not at h
    rw [if_neg (not_lt.2 h), if_pos h, min_eq_left (Real.one_le_exp h)]; ring

theorem gmin_continuous : Continuous gmin := continuous_const.min Real.continuous_exp

theorem gder_measurable : Measurable gder :=
  Measurable.ite measurableSet_Iio Real.measurable_exp measurable_const

theorem deriv_poly_mul_exp (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t ^ 2 / 2)) =
      fun t => (p' t + p t * t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have he : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa using this
    exact h1.exp
  exact ((hp t).mul he).deriv.trans (by ring)

theorem iter4_exp : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 = 3 := by
  have d1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
    have e : (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (fun _ => (1:ℝ)) t * Real.exp (t ^ 2 / 2) := by
      funext t; simp
    rw [e, deriv_poly_mul_exp (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)]
    funext t; ring
  have d2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_mul_exp (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id' t)]
    funext t; ring
  have d3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_poly_mul_exp (fun t => 1 + t ^ 2) (fun t => 2 * t)
      (fun t => ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by simp))]
    funext t; ring
  have d4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) 0 = 3 := by
    rw [deriv_poly_mul_exp (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2)
      (fun t => (((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv
        (by simp))]
    simp
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [d1, d2, d3, d4]

theorem gauss_moment_two : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem gauss_moment_four : ∫ z, z ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  have hf : (fun t : ℝ => Real.exp (0 * t + ((1 : ℝ≥0) : ℝ) * t ^ 2 / 2)) =
      fun t => Real.exp (t ^ 2 / 2) := by funext t; simp
  rw [hf, iter4_exp] at h
  rw [h]; rfl

theorem gauss_integrable_abs_pow (k : ℕ) : Integrable (fun z : ℝ => |z| ^ k) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow'
  simpa using this

theorem gauss_integrable_pow (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 1) := by
  refine (gauss_integrable_abs_pow k).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp

theorem gauss_abs_moments :
    (∫ z, |z| ∂(gaussianReal 0 1)) ≤ 1 ∧ (∫ z, z ^ 2 ∂(gaussianReal 0 1)) = 1 ∧
    (∫ z, |z| ^ 3 ∂(gaussianReal 0 1)) ≤ 2 ∧ (∫ z, z ^ 4 ∂(gaussianReal 0 1)) = 3 ∧
    ∀ k : ℕ, Integrable (fun z : ℝ => |z| ^ k) (gaussianReal 0 1) := by
  refine ⟨?_, gauss_moment_two, ?_, gauss_moment_four, gauss_integrable_abs_pow⟩
  · have hle : ∫ z, |z| ∂(gaussianReal 0 1) ≤ ∫ z, (1 + z ^ 2) / 2 ∂(gaussianReal 0 1) := by
      refine integral_mono (by simpa using gauss_integrable_abs_pow 1)
        (((integrable_const 1).add (gauss_integrable_pow 2)).div_const 2) (fun z => ?_)
      have := sq_abs z; nlinarith [sq_nonneg (|z| - 1)]
    rw [integral_div, integral_add (integrable_const _) (gauss_integrable_pow 2),
      gauss_moment_two] at hle
    simp at hle; linarith
  · have hle : ∫ z, |z| ^ 3 ∂(gaussianReal 0 1) ≤
        ∫ z, (z ^ 2 + z ^ 4) / 2 ∂(gaussianReal 0 1) := by
      refine integral_mono (gauss_integrable_abs_pow 3)
        (((gauss_integrable_pow 2).add (gauss_integrable_pow 4)).div_const 2) (fun z => ?_)
      have h2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      have h4 : z ^ 4 = |z| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
      rw [h2, h4]; nlinarith [sq_nonneg (|z| - 1), abs_nonneg z, sq_nonneg (|z| * (|z| - 1))]
    rw [integral_div, integral_add (gauss_integrable_pow 2) (gauss_integrable_pow 4),
      gauss_moment_two, gauss_moment_four] at hle
    linarith

theorem Phi_eq_integral (x : ℝ) :
    Phi x = ∫ y, (Set.Iic x).indicator (fun _ => (1:ℝ)) y ∂(gaussianReal 0 1) := by
  unfold Phi
  rw [cdf_eq_real]
  exact (integral_indicator_one measurableSet_Iic).symm

theorem Phi_continuous : Continuous Phi := by
  have hns : NullSingletonClass (gaussianReal 0 (1:ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [continuous_iff_continuousAt]
  intro x0
  have hfun : Phi = fun x => ∫ y, (Set.Iic x).indicator (fun _ => (1:ℝ)) y ∂(gaussianReal 0 1) :=
    funext Phi_eq_integral
  rw [hfun]
  refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun x =>
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun y => by
      by_cases h : y ∈ Set.Iic x <;> simp [Set.indicator, h]
  · have hae : ∀ᵐ y ∂(gaussianReal 0 1), y ≠ x0 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hae] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · refine continuousAt_const.congr (f := fun _ => (1:ℝ)) ?_
      filter_upwards [lt_mem_nhds h] with x hx
      simp [Set.indicator, hx.le]
    · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
      filter_upwards [gt_mem_nhds h] with x hx
      simp [Set.indicator, not_le.2 hx]

theorem gauss_nonneg_prob (μ v : ℝ) (hv : 0 < v) :
    (gaussianReal μ v.toNNReal).real (Set.Ici 0) = Phi (μ / Real.sqrt v) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hmap : (gaussianReal μ v.toNNReal).map (fun x => (μ - x) / Real.sqrt v) =
      gaussianReal 0 1 := by
    have : (fun x => (μ - x) / Real.sqrt v) = (fun x => x / Real.sqrt v) ∘ (fun x => μ - x) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_sub,
      gaussianReal_map_div_const]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, hv.le, hv.ne']
  unfold Phi
  rw [cdf_eq_real, ← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
  rw [div_le_div_iff_of_pos_right hs]
  constructor <;> intro h <;> linarith

theorem gauss_anticonc (μ v a b : ℝ) (hv : 0 < v) :
    (gaussianReal μ v.toNNReal).real (Set.Icc a b) ≤ max (b - a) 0 / Real.sqrt v := by
  have hv' : v.toNNReal ≠ 0 := by simp [hv]
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hbound : ∀ x, gaussianPDF μ v.toNNReal x ≤ ENNReal.ofReal (1 / Real.sqrt v) := by
    intro x
    unfold gaussianPDF
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have he : Real.exp (-(x - μ) ^ 2 / (2 * (v.toNNReal : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0:ℝ) ≤ 2 * (v.toNNReal : ℝ) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - μ)]) this
    have h1 : (Real.sqrt (2 * Real.pi * (v.toNNReal : ℝ)))⁻¹ ≤ 1 / Real.sqrt v := by
      rw [Real.coe_toNNReal _ hv.le, one_div]
      refine inv_anti₀ hs (Real.sqrt_le_sqrt ?_)
      nlinarith [Real.pi_gt_three]
    have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * (v.toNNReal : ℝ)))⁻¹ := by positivity
    calc _ ≤ (Real.sqrt (2 * Real.pi * (v.toNNReal : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left he h0
      _ ≤ _ := by rw [mul_one]; exact h1
  have hle : gaussianReal μ v.toNNReal (Set.Icc a b) ≤
      ENNReal.ofReal (1 / Real.sqrt v) * ENNReal.ofReal (max (b - a) 0) := by
    rw [gaussianReal_apply μ hv']
    calc ∫⁻ x in Set.Icc a b, gaussianPDF μ v.toNNReal x
        ≤ ∫⁻ x in Set.Icc a b, ENNReal.ofReal (1 / Real.sqrt v) := lintegral_mono hbound
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 1
        rcases le_total a b with h | h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by linarith), ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_zero]
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← ENNReal.ofReal_mul (by positivity)] at hle
  convert hle using 2
  ring

theorem gauss_gmin_closed (μ v : ℝ) (hv : 0 < v) :
    ∫ y, gmin y ∂(gaussianReal μ v.toNNReal) =
      Phi (μ / Real.sqrt v) + Real.exp (μ + v / 2) * Phi (-Real.sqrt v - μ / Real.sqrt v) := by
  have h := expect_min_one_exp_gaussian μ (Real.sqrt v) (Real.sqrt_pos.2 hv)
  rw [Real.sq_sqrt hv.le] at h
  exact h

theorem gauss_gmin_value (v : ℝ) (hv : 0 < v) :
    ∫ y, gmin y ∂(gaussianReal (-v / 2) v.toNNReal) = 2 * Phi (-(Real.sqrt v) / 2) := by
  rw [gauss_gmin_closed _ _ hv]
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have e1 : -v / 2 / Real.sqrt v = -(Real.sqrt v) / 2 := by
    field_simp; linarith
  rw [e1, show -v / 2 + v / 2 = 0 by ring, Real.exp_zero, one_mul,
    show -Real.sqrt v - -Real.sqrt v / 2 = -Real.sqrt v / 2 by ring]
  ring

theorem gauss_gmin_continuousAt (μ v : ℝ) (hv : 0 < v) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ y, gmin y ∂(gaussianReal p.1 p.2.toNNReal)) (μ, v) := by
  have hev : (fun p : ℝ × ℝ => ∫ y, gmin y ∂(gaussianReal p.1 p.2.toNNReal)) =ᶠ[𝓝 (μ, v)]
      fun p => Phi (p.1 / Real.sqrt p.2) +
        Real.exp (p.1 + p.2 / 2) * Phi (-Real.sqrt p.2 - p.1 / Real.sqrt p.2) := by
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 (μ, v), 0 < p.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds hv)
    filter_upwards [this] with p hp
    exact gauss_gmin_closed p.1 p.2 hp
  refine ContinuousAt.congr ?_ hev.symm
  have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hsqrt : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt p.2) (μ, v) :=
    (Real.continuous_sqrt.comp continuous_snd).continuousAt
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => p.1 / Real.sqrt p.2) (μ, v) :=
    continuous_fst.continuousAt.div hsqrt hs
  refine (Phi_continuous.continuousAt.comp hdiv).add
    (((Real.continuous_exp.comp (continuous_fst.add (continuous_snd.div_const 2))).continuousAt).mul
      (Phi_continuous.continuousAt.comp (hsqrt.neg.sub hdiv)))

theorem gauss_lincomb (n : ℕ) (c : Fin n → ℝ) :
    Measure.map (fun ξ : Fin n → ℝ => ∑ i, c i * ξ i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  have h1 : (fun ξ : Fin n → ℝ => ∑ i, c i * ξ i) =
      (fun p : Fin n → ℝ => ∑ i, p i) ∘ (fun ξ i => c i * ξ i) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (fun i => (measurable_const_mul (c i)).aemeasurable)]
  simp_rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  refine Measure.ext_of_charFun ?_
  rw [charFun_map_sum_pi_eq_prod]
  funext t
  simp only [Finset.prod_apply, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (c i))]
  simp only [NNReal.coe_mk, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  push_cast; ring

theorem chiY_int : Integrable (fun z : ℝ => z ^ 2 - 1) (gaussianReal 0 1) :=
  (gauss_integrable_pow 2).sub (integrable_const 1)

theorem chiY_sq_int : Integrable (fun z : ℝ => (z ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have : (fun z : ℝ => (z ^ 2 - 1) ^ 2) = fun z => z ^ 4 - 2 * z ^ 2 + 1 := by
    funext z; ring
  rw [this]
  exact ((gauss_integrable_pow 4).sub ((gauss_integrable_pow 2).const_mul 2)).add
    (integrable_const 1)

theorem chiY_mean : ∫ z, (z ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
  rw [integral_sub (gauss_integrable_pow 2) (integrable_const 1), gauss_moment_two]; simp

theorem chiY_sq_mean : ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 := by
  have : (fun z : ℝ => (z ^ 2 - 1) ^ 2) = fun z => (z ^ 4 - 2 * z ^ 2) + 1 := by
    funext z; ring
  have hi : Integrable (fun z : ℝ => z ^ 4 - 2 * z ^ 2) (gaussianReal 0 1) :=
    (gauss_integrable_pow 4).sub ((gauss_integrable_pow 2).const_mul 2)
  have hi2 : Integrable (fun z : ℝ => 2 * z ^ 2) (gaussianReal 0 1) :=
    (gauss_integrable_pow 2).const_mul 2
  rw [this, integral_add hi (integrable_const 1), integral_sub (gauss_integrable_pow 4) hi2,
    integral_const_mul, gauss_moment_two, gauss_moment_four]
  simp; norm_num

theorem chiY_pair (n : ℕ) (i j : Fin n) :
    ∫ ξ : Fin n → ℝ, (ξ i ^ 2 - 1) * (ξ j ^ 2 - 1)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = if i = j then 2 else 0 := by
  let F : Fin n → ℝ → ℝ := fun k z =>
    if k = i then (if k = j then (z ^ 2 - 1) ^ 2 else z ^ 2 - 1)
    else if k = j then z ^ 2 - 1 else 1
  have hprod : ∀ ξ : Fin n → ℝ, (ξ i ^ 2 - 1) * (ξ j ^ 2 - 1) = ∏ k, F k (ξ k) := by
    intro ξ
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_single i]
      · simp [F]; ring
      · intro k _ hk; simp [F, hk]
      · simp
    · rw [← Finset.prod_mul_prod_compl {i, j}]
      have hc : ∏ k ∈ ({i, j} : Finset (Fin n))ᶜ, F k (ξ k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [F, hk.1, hk.2]
      rw [hc, mul_one, Finset.prod_pair hij]
      simp [F, hij, Ne.symm hij]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [Finset.prod_eq_single i]
    · simp [F, chiY_sq_mean]
    · intro k _ hk; simp [F, hk]
    · simp
  · rw [if_neg hij, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [F, hij, chiY_mean]

theorem gauss_chi_dev (n : ℕ) (d : Fin n → ℝ) :
    Integrable (fun ξ : Fin n → ℝ => ∑ i, d i * (ξ i ^ 2 - 1))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    ∫ ξ, |∑ i, d i * (ξ i ^ 2 - 1)| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      ≤ Real.sqrt (2 * ∑ i, d i ^ 2) := by
  set P := Measure.pi fun _ : Fin n => gaussianReal 0 (1:ℝ≥0)
  have hYi : ∀ i, MemLp (fun ξ : Fin n → ℝ => ξ i ^ 2 - 1) 2 P := by
    intro i
    have hm : MemLp (fun z : ℝ => z ^ 2 - 1) 2 (gaussianReal 0 1) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact chiY_sq_int
    exact hm.comp_measurePreserving (measurePreserving_eval _ i)
  have hint : Integrable (fun ξ : Fin n → ℝ => ∑ i, d i * (ξ i ^ 2 - 1)) P :=
    integrable_finsetSum _ fun i _ => ((hYi i).integrable one_le_two).const_mul (d i)
  refine ⟨hint, ?_⟩
  set S := fun ξ : Fin n → ℝ => ∑ i, d i * (ξ i ^ 2 - 1)
  have hpair_int : ∀ i j, Integrable (fun ξ : Fin n → ℝ =>
      d i * d j * ((ξ i ^ 2 - 1) * (ξ j ^ 2 - 1))) P :=
    fun i j => ((hYi i).integrable_mul (hYi j)).const_mul _
  have hS2 : ∫ ξ, S ξ ^ 2 ∂P = 2 * ∑ i, d i ^ 2 := by
    have : (fun ξ => S ξ ^ 2) = fun ξ => ∑ i, ∑ j, d i * d j * ((ξ i ^ 2 - 1) * (ξ j ^ 2 - 1)) := by
      funext ξ; simp only [S, sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j]
    have hi : ∀ i, ∫ ξ, ∑ j, d i * d j * ((ξ i ^ 2 - 1) * (ξ j ^ 2 - 1)) ∂P = 2 * d i ^ 2 := by
      intro i
      have hpairP : ∀ j, ∫ ξ, d i * d j * ((ξ i ^ 2 - 1) * (ξ j ^ 2 - 1)) ∂P =
          d i * d j * (if i = j then 2 else 0) := by
        intro j; rw [integral_const_mul]; congr 1; exact chiY_pair n i j
      rw [integral_finsetSum _ fun j _ => hpair_int i j, Finset.sum_congr rfl fun j _ => hpairP j]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.mul_sum]
  have hS2int : Integrable (fun ξ => S ξ ^ 2) P := by
    have : (fun ξ => S ξ ^ 2) = fun ξ => ∑ i, ∑ j, d i * d j * ((ξ i ^ 2 - 1) * (ξ j ^ 2 - 1)) := by
      funext ξ; simp only [S, sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair_int i j
  set A := ∫ ξ, S ξ ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun ξ => sq_nonneg _

  have key : ∀ a : ℝ, 0 < a → ∫ ξ, |S ξ| ∂P ≤ (A / a + a) / 2 := by
    intro a ha
    have : ∫ ξ, |S ξ| ∂P ≤ ∫ ξ, (S ξ ^ 2 / a + a) / 2 ∂P := by
      refine integral_mono hint.abs ((hS2int.div_const a).add (integrable_const a) |>.div_const 2)
        fun ξ => ?_
      have h1 : 0 ≤ (|S ξ| - a) ^ 2 := sq_nonneg _
      have h2 : |S ξ| ^ 2 = S ξ ^ 2 := sq_abs _
      rw [div_add' _ _ _ ha.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith
    rw [integral_div, integral_add (hS2int.div_const a) (integrable_const a), integral_div,
      integral_const] at this
    simpa using this
  rw [← hS2]
  rcases hA.lt_or_eq with hpos | hzero
  · have hsq := Real.sqrt_pos.2 hpos
    have := key (Real.sqrt A) hsq
    have hs2 : A / Real.sqrt A = Real.sqrt A := by
      rw [div_eq_iff hsq.ne', Real.mul_self_sqrt hA]
    rw [hs2] at this; linarith
  · rw [← hzero, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ε hε
    rw [← hzero, zero_div, zero_add] at this
    linarith

noncomputable def phi0 (z : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)

theorem pdf01_eq : gaussianPDFReal 0 1 = phi0 := by
  funext z; simp [gaussianPDFReal, phi0]

theorem phi0_continuous : Continuous phi0 := by unfold phi0; fun_prop

theorem phi0_nonneg (z : ℝ) : 0 ≤ phi0 z := by unfold phi0; positivity

theorem hasDerivAt_phi0 (z : ℝ) : HasDerivAt phi0 (-z * phi0 z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    exact this.congr_deriv (by simp; ring)
  have := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  unfold phi0
  exact this.congr_deriv (by ring)

theorem phi0_integrable : Integrable phi0 := by
  have e : phi0 = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * z ^ 2) := by
    funext z; simp only [phi0]; congr 2; ring
  rw [e]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

theorem zphi0_integrable : Integrable (fun z => z * phi0 z) := by
  have e : (fun z => z * phi0 z) =
      fun z => (Real.sqrt (2 * Real.pi))⁻¹ * (z * Real.exp (-(1/2) * z ^ 2)) := by
    funext z; simp only [phi0]; rw [show -z ^ 2 / 2 = -(1/2) * z ^ 2 by ring]; ring
  rw [e]; exact (integrable_mul_exp_neg_mul_sq (by norm_num)).const_mul _

theorem phi0_tendsto_atTop : Tendsto phi0 atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => -z ^ 2 / 2) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const
      (two_pos : (0:ℝ) < 2))
    exact this.congr fun z => by simp [neg_div]
  have := (Real.tendsto_exp_atBot.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at this
  exact this.congr fun z => rfl

theorem phi0_tendsto_atBot : Tendsto phi0 atBot (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => -z ^ 2 / 2) atBot atBot := by
    have := tendsto_neg_atTop_atBot.comp ((((tendsto_pow_atTop two_ne_zero).comp
      tendsto_neg_atBot_atTop)).atTop_div_const (two_pos : (0:ℝ) < 2))
    exact this.congr fun z => by simp [neg_div]
  have := (Real.tendsto_exp_atBot.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at this
  exact this.congr fun z => rfl

theorem hasDerivAt_gmin {y : ℝ} (hy : y ≠ 0) : HasDerivAt gmin (gder y) y := by
  rcases lt_or_gt_of_ne hy with h | h
  · have he : gmin =ᶠ[𝓝 y] Real.exp := by
      filter_upwards [gt_mem_nhds h] with x hx
      simp [gmin, Real.exp_le_one_iff.2 hx.le]
    rw [show gder y = Real.exp y by simp [gder, h]]
    exact (Real.hasDerivAt_exp y).congr_of_eventuallyEq he
  · have he : gmin =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with x hx
      simp [gmin, Real.one_le_exp hx.le]
    rw [show gder y = 0 by simp [gder, not_lt.2 h.le]]
    exact (hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq he

theorem gder_abs_le (y : ℝ) : |gder y| ≤ 1 := by
  unfold gder
  split_ifs with h
  · rw [abs_of_pos (Real.exp_pos y)]; exact Real.exp_le_one_iff.2 h.le
  · simp

theorem stein_gmin (s w : ℝ) :
    ∫ z, z * gmin (s * z + w) ∂(gaussianReal 0 1) =
      s * ∫ z, gder (s * z + w) ∂(gaussianReal 0 1) := by
  by_cases hs : s = 0
  · subst hs
    simp only [zero_mul, zero_add]
    rw [integral_mul_const, integral_id_gaussianReal]; simp
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul h1, integral_gaussianReal_eq_integral_smul h1,
    pdf01_eq]
  simp only [smul_eq_mul]
  set c : ℝ := -w / s
  set G : ℝ → ℝ := fun z => phi0 z * (z * gmin (s * z + w))
  set D : ℝ → ℝ := fun z => s * (phi0 z * gder (s * z + w))
  set F : ℝ → ℝ := fun z => gmin (s * z + w) * phi0 z
  have hGc : Continuous G := phi0_continuous.mul (continuous_id.mul
      (gmin_continuous.comp ((continuous_const.mul continuous_id).add continuous_const)))
  have hG : Integrable G := by
    refine zphi0_integrable.mono hGc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [G, Real.norm_eq_abs, abs_mul]
    have := (gmin_mem (s * z + w))
    rw [abs_of_nonneg this.1, abs_of_nonneg (phi0_nonneg z)]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg z) (phi0_nonneg z)) (sub_nonneg.2 this.2)]
  have hD0 : Integrable (fun z => phi0 z * gder (s * z + w)) := by
    refine phi0_integrable.mono ((phi0_continuous.measurable.mul (gder_measurable.comp
      ((measurable_const.mul measurable_id).add measurable_const))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (phi0_nonneg z)]
    nlinarith [gder_abs_le (s * z + w), phi0_nonneg z]
  have hD : Integrable D := hD0.const_mul s
  have hF'int : Integrable (fun z => D z - G z) := hD.sub hG
  have hFcont : Continuous F :=
    (gmin_continuous.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
      phi0_continuous
  have hderiv : ∀ z, z ≠ c → HasDerivAt F (D z - G z) z := by
    intro z hz
    have hne : s * z + w ≠ 0 := by
      intro h0; apply hz; simp only [c]; field_simp; linarith
    have hin : HasDerivAt (fun z => s * z + w) s z := by
      have := ((hasDerivAt_id' z).const_mul s).add_const w
      exact this.congr_deriv (by ring)
    have hg := HasDerivAt.comp z (hasDerivAt_gmin hne) hin
    exact (hg.mul (hasDerivAt_phi0 z)).congr_deriv (by simp only [D, G, Function.comp]; ring)
  have hFbound : ∀ z, ‖F z‖ ≤ phi0 z := by
    intro z
    simp only [F, Real.norm_eq_abs, abs_mul]
    have := (gmin_mem (s * z + w))
    rw [abs_of_nonneg this.1, abs_of_nonneg (phi0_nonneg z)]
    nlinarith [phi0_nonneg z]
  have hTop : Tendsto F atTop (𝓝 0) := squeeze_zero_norm hFbound phi0_tendsto_atTop
  have hBot : Tendsto F atBot (𝓝 0) := squeeze_zero_norm hFbound phi0_tendsto_atBot
  have I1 : ∫ z in Set.Ioi c, (D z - G z) = 0 - F c :=
    integral_Ioi_of_hasDerivAt_of_tendsto hFcont.continuousWithinAt
      (fun z hz => hderiv z (ne_of_gt hz)) hF'int.integrableOn hTop
  have I2 : ∫ z in Set.Iic c, (D z - G z) = F c - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto hFcont.continuousWithinAt
      (fun z hz => hderiv z (ne_of_lt hz)) hF'int.integrableOn hBot
  have htot : ∫ z, (D z - G z) = 0 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := c),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF'int.integrableOn hF'int.integrableOn, I1, I2]
    ring
  rw [integral_sub hD hG] at htot
  have : ∫ z, G z = ∫ z, D z := by linarith
  simp only [G, D] at this
  rw [this, integral_const_mul]

end Roberts1997.RWM.B2



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

theorem gmin_lip (x y : ℝ) : |gmin x - gmin y| ≤ |x - y| := by
  apply B2.gmin_lip <;> assumption

theorem gmin_mem (y : ℝ) : 0 ≤ gmin y ∧ gmin y ≤ 1 := by
  apply B2.gmin_mem <;> assumption

theorem gder_eq (y : ℝ) : gder y = gmin y - if 0 ≤ y then 1 else 0 := by
  apply B2.gder_eq <;> assumption

theorem stein_gmin (s w : ℝ) :
    ∫ z, z * gmin (s * z + w) ∂(gaussianReal 0 1) =
      s * ∫ z, gder (s * z + w) ∂(gaussianReal 0 1) := by
  apply B2.stein_gmin <;> assumption

theorem gauss_gmin_continuousAt (μ v : ℝ) (hv : 0 < v) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ y, gmin y ∂(gaussianReal p.1 p.2.toNNReal)) (μ, v) := by
  apply B2.gauss_gmin_continuousAt <;> assumption

theorem gauss_gmin_value (v : ℝ) (hv : 0 < v) :
    ∫ y, gmin y ∂(gaussianReal (-v / 2) v.toNNReal) = 2 * Phi (-(Real.sqrt v) / 2) := by
  apply B2.gauss_gmin_value <;> assumption

theorem gauss_nonneg_prob (μ v : ℝ) (hv : 0 < v) :
    (gaussianReal μ v.toNNReal).real (Set.Ici 0) = Phi (μ / Real.sqrt v) := by
  apply B2.gauss_nonneg_prob <;> assumption

theorem Phi_continuous : Continuous Phi := by
  apply B2.Phi_continuous <;> assumption

theorem gauss_anticonc (μ v a b : ℝ) (hv : 0 < v) :
    (gaussianReal μ v.toNNReal).real (Set.Icc a b) ≤ max (b - a) 0 / Real.sqrt v := by
  apply B2.gauss_anticonc <;> assumption

theorem gauss_lincomb (n : ℕ) (c : Fin n → ℝ) :
    Measure.map (fun ξ : Fin n → ℝ => ∑ i, c i * ξ i)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  apply B2.gauss_lincomb <;> assumption

theorem gauss_chi_dev (n : ℕ) (d : Fin n → ℝ) :
    Integrable (fun ξ : Fin n → ℝ => ∑ i, d i * (ξ i ^ 2 - 1))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    ∫ ξ, |∑ i, d i * (ξ i ^ 2 - 1)| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
      ≤ Real.sqrt (2 * ∑ i, d i ^ 2) := by
  apply B2.gauss_chi_dev <;> assumption

theorem gauss_abs_moments :
    (∫ z, |z| ∂(gaussianReal 0 1)) ≤ 1 ∧ (∫ z, z ^ 2 ∂(gaussianReal 0 1)) = 1 ∧
    (∫ z, |z| ^ 3 ∂(gaussianReal 0 1)) ≤ 2 ∧ (∫ z, z ^ 4 ∂(gaussianReal 0 1)) = 3 ∧
    ∀ k : ℕ, Integrable (fun z : ℝ => |z| ^ k) (gaussianReal 0 1) := by
  apply B2.gauss_abs_moments <;> assumption

end Roberts1997.RWM


