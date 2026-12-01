-- Prove2me | solution 1 for BOLDSelect.Balance.balanceSum_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:49:42.146244+00:00
-- url     : https://prove2.me/submissions/22e8feaa-f983-448f-8859-5eb81e7bd0ee

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma expφ_le (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : u / θ - 1 - Real.log (u / θ) ≤ (u - θ) ^ 2 / (u * θ) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hu)
  rw [Real.log_div hθ.ne' hu.ne'] at h
  rw [Real.log_div hu.ne' hθ.ne']
  have e : (u - θ) ^ 2 / (u * θ) = u / θ - 1 + (θ / u - 1) := by field_simp; ring
  rw [e]; linarith

lemma expφ_ge_sq (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    (Real.sqrt (u / θ) - 1) ^ 2 ≤ u / θ - 1 - Real.log (u / θ) := by
  have ht : 0 < u / θ := div_pos hu hθ
  set t := u / θ
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht.le]; ring
  have := Real.log_le_sub_one_of_pos hs0
  rw [hlog]; nlinarith

lemma expφ_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε ^ 2 / (9 * B ^ 2)) 1 ≤ u / θ - 1 - Real.log (u / θ) := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  refine le_trans ?_ (expφ_ge_sq u θ hu hθ)
  have ht : 0 < u / θ := div_pos hu hθ
  set s := Real.sqrt (u / θ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = u / θ := Real.sq_sqrt ht.le
  by_cases h2 : s ≤ 2
  · refine le_trans (min_le_left _ _) ?_
    -- `(s-1)^2 (s+1)^2 = ((u-θ)/θ)^2 ≥ ε^2/B^2`
    have hdiff : (s - 1) ^ 2 * (s + 1) ^ 2 = ((u - θ) / θ) ^ 2 := by
      have : (s - 1) * (s + 1) = (u - θ) / θ := by
        rw [show (s - 1) * (s + 1) = s ^ 2 - 1 by ring, hsq]; field_simp
      rw [← this]; ring
    have hq : ε ^ 2 / B ^ 2 ≤ ((u - θ) / θ) ^ 2 := by
      rw [div_pow, ← sq_abs (u - θ)]
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hε0.le hε.le 2) (by positivity)
        (pow_le_pow_left₀ hθ.le hθB 2)
    have h9 : (s + 1) ^ 2 ≤ 9 := by nlinarith
    have hpos : 0 < (s + 1) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : ε ^ 2 / B ^ 2 * B ^ 2 = ε ^ 2 := by field_simp
    have h3 : ε ^ 2 ≤ ((u - θ) / θ) ^ 2 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg B); linarith
    nlinarith [sq_nonneg (s - 1)]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith

lemma expD_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε / (2 * B ^ 2)) (1 / (2 * B)) ≤ |1 / θ - 1 / u| := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  have e : |1 / θ - 1 / u| = |u - θ| / (u * θ) := by
    rw [show 1 / θ - 1 / u = (u - θ) / (u * θ) by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < u * θ)]
  rw [e]
  by_cases h : u ≤ 2 * B
  · refine le_trans (min_le_left _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : u * θ ≤ 2 * B * B := mul_le_mul h hθB hθ.le (by positivity)
    nlinarith
  · refine le_trans (min_le_right _ _) ?_
    push Not at h
    have h1 : u / 2 ≤ |u - θ| := by
      rw [abs_of_pos (by linarith)]; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith


lemma gam_pdf_meas (k r : ℝ) : Measurable (gammaPDF k r) :=
  (measurable_gammaPDFReal k r).ennreal_ofReal

lemma gam_pdf_mul (k r x : ℝ) (hk : 0 < k) (hr : 0 < r) :
    (gammaPDF k r x).toReal • x =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) x := by
  rw [smul_eq_mul]
  by_cases h : 0 < x
  · rw [gammaPDF_of_nonneg h.le, indicator_of_mem (show x ∈ Ioi (0:ℝ) from h),
      ENNReal.toReal_ofReal (by positivity), Real.rpow_sub_one h.ne']
    field_simp
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h)]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 h) h0)]; simp

lemma gam_integrableOn (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := r) (by linarith)
    (by norm_num) hr
  have h2 := h.const_mul (r ^ k / Real.Gamma k)
  exact IntegrableOn.congr_fun h2 (fun x _ => by simp [Real.rpow_one]) measurableSet_Ioi

lemma gam_integrable (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : Integrable id (gammaMeasure k r) := by
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • id x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact gam_integrableOn k r hk hr

lemma gam_mean (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : ∫ x, x ∂(gammaMeasure k r) = k / r := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integral_indicator measurableSet_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := r) (by linarith) hr
  have e : ∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x)) =
      ∫ t in Ioi (0:ℝ), t ^ (k + 1 - 1) * Real.exp (-(r * t)) := by
    congr 1; funext t; norm_num
  rw [e, h, Real.Gamma_add_one hk.ne', Real.div_rpow zero_le_one hr.le, Real.one_rpow,
    Real.rpow_add_one hr.ne']
  have hΓ := (Real.Gamma_pos_of_pos hk).ne'
  have hrk := (Real.rpow_pos_of_pos hr k).ne'
  field_simp

lemma gam_Iic_zero (k r : ℝ) : gammaMeasure k r (Iic 0) = 0 := by
  unfold gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos (le_refl 0)

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
  (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
include hk hFam
set_option linter.unusedSectionVars false

lemma gmf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((k x * (u / θ - 1 - Real.log (u / θ)) : ℝ) : EReal) := by
  rw [rateI_gamma Fam k hk hFam x u θ hθ, if_pos hu]

lemma gmf_rateI_top_u (x : Fin M) (u θ : ℝ) (hu : u ≤ 0) (hθ : 0 < θ) :
    rateI Fam x u θ = ⊤ := by
  rw [rateI_gamma Fam k hk hFam x u θ hθ, if_neg (not_lt.2 hu)]

lemma gmf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma gmf_effDom (x : Fin M) : effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  apply Subset.antisymm
  · intro p hp
    have hS : {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
    have hp' : rateI Fam x p.1 p.2 ≠ ⊤ := mem_of_mem_nhds hS
    by_cases hθ : 0 < p.2
    · refine ⟨?_, hθ⟩
      by_contra hu
      exact hp' (gmf_rateI_top_u Fam k hk hFam x p.1 p.2 (not_lt.1 hu) hθ)
    · exfalso
      by_cases hne : p.1 = p.2
      · have hcont : Continuous (fun t : ℝ => (p.1, p.2 - t)) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, p.2 - t) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
          apply hcont.continuousAt.preimage_mem_nhds
          simpa using hS
        obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
        have ht0' : 0 < t := ht0
        exact ht (gmf_rateI_top_θ Fam k hk hFam x p.1 (p.2 - t) (by linarith [not_lt.1 hθ])
          (by rw [hne]; linarith))
      · exact hp' (gmf_rateI_top_θ Fam k hk hFam x p.1 p.2 (not_lt.1 hθ) hne)
  · intro p hp
    have hO : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_mono ?_ (hO.interior_eq.symm ▸ hp)
    intro q hq
    rw [Set.mem_ofPred_eq, gmf_rateI_pos Fam k hk hFam x q.1 q.2 hq.1 hq.2]
    exact EReal.coe_ne_top _

lemma gmf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = k x * (1 / θ - 1 / u) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => k x * (v / θ - 1 - Real.log (v / θ)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [gmf_rateI_pos Fam k hk hFam x v θ hv hθ, EReal.toReal_coe]
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => k x * (v / θ - 1 - Real.log (v / θ)))
      (k x * (1 / θ - (1 / θ) / (u / θ))) u := by
    have h1 : HasDerivAt (fun v => v / θ) (1 / θ) u := by
      simpa using (hasDerivAt_id u).div_const θ
    exact ((h1.sub_const 1).sub (h1.log (by positivity))).const_mul (k x)
  rw [hd.deriv]
  field_simp

lemma gmf_rateD_hasDeriv (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    HasDerivAt (fun v => rateD Fam x v θ) (k x / u ^ 2) u := by
  have hloc : (fun v => rateD Fam x v θ) =ᶠ[𝓝 u] fun v => k x * (1 / θ - 1 / v) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact gmf_rateD Fam k hk hFam x v θ hv hθ
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have := ((hasDerivAt_inv hu.ne').const_sub (1 / θ)).const_mul (k x)
  have e1 : (fun v => k x * (1 / θ - 1 / v)) = fun y => k x * (1 / θ - y⁻¹) := by
    funext v; simp [one_div]
  have e2 : k x / u ^ 2 = k x * - -(u ^ 2)⁻¹ := by rw [neg_neg, div_eq_mul_inv]
  rw [e1, e2]
  exact this

end family

end BOLDSelect.Balance


open Finset

namespace BOLDSelect.Balance

lemma g6_whm_mem (A B p q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hp : 0 < p) (hq : 0 < q) :
    (A + B) / (A / p + B / q) ∈ uIcc p q := by
  have hT : 0 < A / p + B / q := by
    rcases eq_or_lt_of_le hA with h | h
    · rw [← h] at hAB ⊢; simp only [zero_div, zero_add] at hAB ⊢; positivity
    · have : 0 ≤ B / q := by positivity
      have : 0 < A / p := by positivity
      linarith
  rcases le_total p q with h | h
  · rw [uIcc_of_le h]
    constructor
    · rw [le_div_iff₀ hT]
      have : p * (A / p + B / q) = A + B * (p / q) := by field_simp
      rw [this]
      have : p / q ≤ 1 := (div_le_one hq).2 h
      nlinarith
    · rw [div_le_iff₀ hT]
      have : q * (A / p + B / q) = A * (q / p) + B := by field_simp
      rw [this]
      have : 1 ≤ q / p := (one_le_div hp).2 h
      nlinarith
  · rw [uIcc_of_ge h]
    constructor
    · rw [le_div_iff₀ hT]
      have : q * (A / p + B / q) = A * (q / p) + B := by field_simp
      rw [this]
      have : q / p ≤ 1 := (div_le_one hp).2 h
      nlinarith
    · rw [div_le_iff₀ hT]
      have : p * (A / p + B / q) = A + B * (p / q) := by field_simp
      rw [this]
      have : 1 ≤ p / q := (one_le_div hq).2 h
      nlinarith

lemma g6_pos_of_mem {p q v : ℝ} (hp : 0 < p) (hq : 0 < q) (hv : v ∈ uIcc p q) : 0 < v := by
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hv; linarith [hv.1]
  · rw [uIcc_of_ge h] at hv; linarith [hv.1]

/-- for gamma families the solution of (10) is the weighted harmonic mean -/
lemma g6_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) :
    root Fam N θ x y = ((N x : ℝ) * k x + (N y : ℝ) * k y) /
      ((N x : ℝ) * k x / θ x + (N y : ℝ) * k y / θ y) := by
  set A := (N x : ℝ) * k x with hA
  set B := (N y : ℝ) * k y with hB
  have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (hk x).le
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (hk y).le
  have hAB : 0 < A + B := by
    rcases Nat.eq_zero_or_pos (N x) with h | h
    · have hy : 0 < N y := by omega
      have : 0 < B := mul_pos (by exact_mod_cast hy) (hk y)
      linarith
    · have : 0 < A := mul_pos (by exact_mod_cast h) (hk x)
      linarith
  set u := (A + B) / (A / θ x + B / θ y) with hu
  have hmem : u ∈ uIcc (θ x) (θ y) := g6_whm_mem A B (θ x) (θ y) hA0 hB0 hAB hθx hθy
  have h10 : ∀ v ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x v (θ x) + (N y : ℝ) * rateD Fam y v (θ y) =
        (A / θ x + B / θ y) - (A + B) / v := fun v hv => by
    have hv0 := g6_pos_of_mem hθx hθy hv
    rw [gmf_rateD Fam k hk hFam x v (θ x) hv0 hθx, gmf_rateD Fam k hk hFam y v (θ y) hv0 hθy, hA, hB]
    field_simp
    ring
  have hT : A / θ x + B / θ y ≠ 0 := by
    intro h0
    have hu0 := g6_pos_of_mem hθx hθy hmem
    rw [hu, h0, div_zero] at hu0; exact lt_irrefl _ hu0
  have heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
    rw [h10 u hmem, hu, div_div_cancel₀ hAB.ne', sub_self]
  have hex : ∃ v ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x v (θ x) + (N y : ℝ) * rateD Fam y v (θ y) = 0 := ⟨u, hmem, heq⟩
  unfold root
  rw [dif_pos hex]
  obtain ⟨hcm, hcs⟩ := hex.choose_spec
  have hc0 := g6_pos_of_mem hθx hθy hcm
  rw [h10 _ hcm, sub_eq_zero] at hcs
  rw [hu, hcs, div_div_cancel₀ hAB.ne']

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hN : ∀ x, x ≠ b → 0 < N b + N x) (U : Fin M → ℝ)
    (hU : ∀ x, U x = ((N b : ℝ) * k b + (N x : ℝ) * k x) /
      ((N b : ℝ) * k b / θ b + (N x : ℝ) * k x / θ x)) :
    balanceSum Fam N θ b = ∑ x ∈ univ.erase b,
      ENNReal.ofReal (k b * (U x / θ b - 1 - Real.log (U x / θ b))) /
        ENNReal.ofReal (k x * (U x / θ x - 1 - Real.log (U x / θ x))) := by
  unfold balanceSum
  refine sum_congr rfl fun x hx => ?_
  have hxb : x ≠ b := ne_of_mem_erase hx
  have hr := g6_root Fam k hk hFam N θ b x (hθ b) (hθ x) (hN x hxb)
  rw [← hU x] at hr
  have hmem : U x ∈ uIcc (θ b) (θ x) := by
    rw [hU x]
    refine g6_whm_mem _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) (hk b).le)
      (mul_nonneg (Nat.cast_nonneg _) (hk x).le) ?_ (hθ b) (hθ x)
    rcases Nat.eq_zero_or_pos (N b) with h | h
    · have hy : 0 < N x := by have := hN x hxb; omega
      have : 0 < (N x : ℝ) * k x := mul_pos (by exact_mod_cast hy) (hk x)
      have : 0 ≤ (N b : ℝ) * k b := mul_nonneg (Nat.cast_nonneg _) (hk b).le
      linarith
    · have : 0 < (N b : ℝ) * k b := mul_pos (by exact_mod_cast h) (hk b)
      have : 0 ≤ (N x : ℝ) * k x := mul_nonneg (Nat.cast_nonneg _) (hk x).le
      linarith
  have hu0 := g6_pos_of_mem (hθ b) (hθ x) hmem
  unfold rateE
  rw [hr, gmf_rateI_pos Fam k hk hFam b (U x) (θ b) hu0 (hθ b),
    gmf_rateI_pos Fam k hk hFam x (U x) (θ x) hu0 (hθ x),
    EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
