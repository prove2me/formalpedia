-- Prove2me | solution 1 for ObsArrivalPricing.optimal_c
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:28:51.808773+00:00
-- url     : https://prove2.me/submissions/33c9c77a-841a-4ab9-b08a-afe2469208b4

import Mathlib
import Definitions.hex_4f.hex_59.Def_ObsArrivalPricing_Model
import Theorems.hex_ac.hex_bb.Thm_ValuePersPricing_Deviation_lambertWm1_facts

open MeasureTheory Set Filter Topology ObsArrivalPricing ValuePersPricing.Deviation
open scoped ENNReal

/-- Lower bound for `log ((1 + t) / (1 - t))` on `[0, 1)`. -/
private lemma log_ratio_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  set φ : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  have hcont : ContinuousOn φ (Icc 0 t) := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hdiv : ContinuousAt (fun y : ℝ => (1 + y) / (1 - y)) x :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h2.ne'
    have hlog : ContinuousAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) x :=
      hdiv.log (div_pos h1 h2).ne'
    have hpoly : ContinuousAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)) x := by fun_prop
    exact (hlog.sub hpoly).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Icc 0 t),
      HasDerivAt φ (2 * x ^ 6 / (1 - x ^ 2)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1.ne'
      simpa using this
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h2.ne'
      simpa using this
    have hdlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
        (1 / (1 + x) - (-1 / (1 - x))) x := by
      have heq : (fun y : ℝ => Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x]
          (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) := by
        filter_upwards [Ioo_mem_nhds hx.1 (lt_trans hx.2 ht1)] with y hy
        exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
      exact (hd1.sub hd2).congr_of_eventuallyEq heq
    have hdpoly : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + x ^ 2 + x ^ 4)) x := by
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 3
        have hv : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by norm_num
        rwa [hv] at h
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
        have h := (hasDerivAt_pow 5 x).div_const 5
        have hv : ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 5 = x ^ 4 := by norm_num
        rwa [hv] at h
      exact (((hasDerivAt_id x).add h3).add h5).const_mul 2
    have hdiff := hdlog.sub hdpoly
    have hv : 1 / (1 + x) - -1 / (1 - x) - 2 * (1 + x ^ 2 + x ^ 4) =
        2 * x ^ 6 / (1 - x ^ 2) := by
      have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [h1.ne', h2.ne', h12]
      ring
    rwa [hv] at hdiff
  have hmono : MonotoneOn φ (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    · intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Icc] at hx
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have h0t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hφ0 : φ 0 = 0 := by simp [φ]
  simp only [φ] at h0t hφ0
  linarith

/-- Upper bound for `log ((1 + t) / (1 - t))` on `[0, 1)`. -/
private lemma log_ratio_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith
  set ψ : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - t ^ 2))) - Real.log ((1 + x) / (1 - x))
  have hcont : ContinuousOn ψ (Icc 0 t) := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hdiv : ContinuousAt (fun y : ℝ => (1 + y) / (1 - y)) x :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h2.ne'
    have hlog : ContinuousAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) x :=
      hdiv.log (div_pos h1 h2).ne'
    have hpoly : ContinuousAt
        (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - t ^ 2)))) x := by
      fun_prop
    exact (hpoly.sub hlog).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Icc 0 t),
      HasDerivAt ψ (2 * x ^ 6 * (1 / (1 - t ^ 2) - 1 / (1 - x ^ 2))) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1.ne'
      simpa using this
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h2.ne'
      simpa using this
    have hdlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
        (1 / (1 + x) - (-1 / (1 - x))) x := by
      have heq : (fun y : ℝ => Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x]
          (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) := by
        filter_upwards [Ioo_mem_nhds hx.1 (lt_trans hx.2 ht1)] with y hy
        exact Real.log_div (by linarith [hy.1]) (by linarith [hy.2])
      exact (hd1.sub hd2).congr_of_eventuallyEq heq
    have hdpoly : HasDerivAt
        (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - t ^ 2))))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2))) x := by
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 3
        have hv : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by norm_num
        rwa [hv] at h
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
        have h := (hasDerivAt_pow 5 x).div_const 5
        have hv : ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 5 = x ^ 4 := by norm_num
        rwa [hv] at h
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / (7 * (1 - t ^ 2))) (x ^ 6 / (1 - t ^ 2)) x := by
        have h := (hasDerivAt_pow 7 x).div_const (7 * (1 - t ^ 2))
        have hv : ((7 : ℕ) : ℝ) * x ^ (7 - 1) / (7 * (1 - t ^ 2)) = x ^ 6 / (1 - t ^ 2) := by
          norm_num; field_simp [ht2_pos.ne']
        rwa [hv] at h
      exact ((((hasDerivAt_id x).add h3).add h5).add h7).const_mul 2
    have hdiff := hdpoly.sub hdlog
    have hv : 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2)) -
        (1 / (1 + x) - -1 / (1 - x)) =
        2 * x ^ 6 * (1 / (1 - t ^ 2) - 1 / (1 - x ^ 2)) := by
      have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [h1.ne', h2.ne', h12, ht2_pos.ne']
      ring
    rwa [hv] at hdiff
  have hmono : MonotoneOn ψ (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    · intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      rw [interior_Icc] at hx
      have hx2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hdiff : 0 ≤ 1 / (1 - t ^ 2) - 1 / (1 - x ^ 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le ht2_pos hle
      positivity
  have h0t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  simp only [ψ] at h0t hψ0
  linarith

private lemma log_gt_one_lower {x : ℝ} (hx : 1 < x) :
    let t := (x - 1) / (x + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log x := by
  intro t
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (1 + t) / (1 - t) = x := by
    simp only [t]
    have h1 : x + 1 ≠ 0 := by linarith
    field_simp [h1]
    ring
  have h := log_ratio_lower ht0 ht1
  rwa [hratio] at h

private lemma log_gt_one_upper {x : ℝ} (hx : 1 < x) :
    let t := (x - 1) / (x + 1)
    Real.log x ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  intro t
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (1 + t) / (1 - t) = x := by
    simp only [t]
    have h1 : x + 1 ≠ 0 := by linarith
    field_simp [h1]
    ring
  have h := log_ratio_upper ht0 ht1
  rwa [hratio] at h

theorem solution :
    cStar ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn ratioBound (Ioo (0 : ℝ) 1) cStar ∧
      ratioBound cStar = voBound ∧ (0.284 : ℝ) < cStar ∧ cStar < 0.285 ∧
      (4.91 : ℝ) < voBound ∧ voBound < 4.911 := by
  -- Step 1: Extract Lambert W_{-1} properties at x0 = -1 / (2 * sqrt(e))
  set x0 : ℝ := -1 / (2 * Real.sqrt (Real.exp 1)) with hx0_def
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsqe_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr he_pos
  have he_lt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqe_lt2 : Real.sqrt (Real.exp 1) < 2 := by
    have : Real.sqrt (Real.exp 1) < Real.sqrt 4 := Real.sqrt_lt_sqrt he_pos.le he_lt4
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hx0_ge : -1 / Real.exp 1 ≤ x0 := by
    rw [hx0_def, neg_div, neg_div, neg_le_neg_iff]
    apply one_div_le_one_div_of_le he_pos
    have hsq : Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp 1) = Real.exp 1 :=
      Real.mul_self_sqrt he_pos.le
    nlinarith
  have hx0_neg : x0 < 0 := by rw [hx0_def]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hW := lambertWm1_facts.2.2.1 x0 hx0_ge hx0_neg
  have hw_le : wStar ≤ -1 := hW.1
  have hw_eq : wStar * Real.exp wStar = x0 := hW.2.1
  -- Fundamental algebraic identities for cStar and voBound
  have hexp_half : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (1 / 2 : ℝ)), sq, ← Real.exp_add]
    norm_num
  have hcStar_pos : 0 < cStar := Real.exp_pos _
  have hcStar_le_emhalf : cStar ≤ Real.exp (-1 / 2 : ℝ) := by
    unfold cStar
    exact Real.exp_le_exp.mpr (by linarith)
  have hcStar_lt1 : cStar < 1 := by
    calc cStar ≤ Real.exp (-1 / 2 : ℝ) := hcStar_le_emhalf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have hcStar_mem : cStar ∈ Ioo (0 : ℝ) 1 := ⟨hcStar_pos, hcStar_lt1⟩
  have hlog_cStar : Real.log cStar = wStar + 1 / 2 := Real.log_exp _
  have hw_mul_cStar : wStar * cStar = -1 / 2 := by
    calc wStar * cStar
        = wStar * (Real.exp wStar * Real.exp (1 / 2 : ℝ)) := by rw [cStar, Real.exp_add]
      _ = (wStar * Real.exp wStar) * Real.sqrt (Real.exp 1) := by rw [hexp_half]; ring
      _ = (-1 / (2 * Real.sqrt (Real.exp 1))) * Real.sqrt (Real.exp 1) := by rw [hw_eq, hx0_def]
      _ = -1 / 2 := by field_simp [hsqe_pos.ne']
  have hratio_eq : ratioBound cStar = voBound := by
    unfold ratioBound voBound
    rw [Real.log_div one_ne_zero hcStar_pos.ne', Real.log_one, zero_sub, hlog_cStar]
    have hsq : (1 - cStar) ^ 2 = (Real.exp (wStar + 1 / 2) - 1) ^ 2 := by
      unfold cStar; ring
    rw [hsq]
    ring
  have hvoBound_inv : voBound = 1 / (cStar * (1 - cStar)) := by
    rw [← hratio_eq, ratioBound, Real.log_div one_ne_zero hcStar_pos.ne', Real.log_one, zero_sub,
      hlog_cStar]
    have hc1_ne : 1 - cStar ≠ 0 := by linarith
    field_simp [hcStar_pos.ne', hc1_ne]
    linarith
  -- Step 2: Analyze h(c) = c - 1 - 2 c log c on (0, 1) and prove IsMinOn ratioBound (Ioo 0 1) cStar
  set h : ℝ → ℝ := fun c => c - 1 - 2 * c * Real.log c with hh_def
  have hh_cStar : h cStar = 0 := by
    simp only [h, hlog_cStar]
    linarith
  have hh_one : h 1 = 0 := by simp [h]
  have hh_deriv : ∀ c : ℝ, 0 < c → HasDerivAt h (-1 - 2 * Real.log c) c := by
    intro c hc
    have h1 : HasDerivAt (fun x : ℝ => x - 1) (1 - 0) c :=
      (hasDerivAt_id c).sub (hasDerivAt_const c (1 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => 2 * x * Real.log x)
        ((2 * 1) * Real.log c + 2 * c * c⁻¹) c := by
      have hm : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) c := (hasDerivAt_id c).const_mul 2
      exact hm.mul (Real.hasDerivAt_log hc.ne')
    have hdiff : HasDerivAt h ((1 - 0) - ((2 * 1) * Real.log c + 2 * c * c⁻¹)) c := h1.sub h2
    have hv : (1 - 0) - ((2 * 1) * Real.log c + 2 * c * c⁻¹) = -1 - 2 * Real.log c := by
      field_simp [hc.ne']
      ring
    rwa [hv] at hdiff
  have hh_cont : ContinuousOn h (Ioi 0) := by
    intro c hc
    exact (hh_deriv c hc).continuousAt.continuousWithinAt
  have hh_strictMono : StrictMonoOn h (Ioc 0 (Real.exp (-1 / 2 : ℝ))) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _) (hh_cont.mono fun _ hx => hx.1)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hh_deriv x hx.1).deriv]
    have hlog_lt : Real.log x < -1 / 2 := by
      rw [Real.log_lt_iff_lt_exp hx.1]
      exact hx.2
    linarith
  have hh_antitone : AntitoneOn h (Icc (Real.exp (-1 / 2 : ℝ)) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hh_cont.mono fun _ hx => lt_of_lt_of_le (Real.exp_pos _) hx.1)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hh_deriv x (lt_trans (Real.exp_pos _) hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_trans (Real.exp_pos _) hx.1
      rw [(hh_deriv x hxpos).deriv]
      have hlog_gt : -1 / 2 < Real.log x := by
        rw [← Real.log_exp (-1 / 2 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) hx.1
      linarith
  have hh_nonpos_left : ∀ c ∈ Ioc 0 cStar, h c ≤ 0 := by
    intro c hc
    rw [← hh_cStar]
    exact hh_strictMono.monotoneOn ⟨hc.1, le_trans hc.2 hcStar_le_emhalf⟩
      ⟨hcStar_pos, hcStar_le_emhalf⟩ hc.2
  have hh_nonneg_right : ∀ c ∈ Ico cStar 1, 0 ≤ h c := by
    intro c hc
    by_cases hle : c ≤ Real.exp (-1 / 2 : ℝ)
    · rw [← hh_cStar]
      exact hh_strictMono.monotoneOn ⟨hcStar_pos, hcStar_le_emhalf⟩
        ⟨lt_of_lt_of_le hcStar_pos hc.1, hle⟩ hc.1
    · push Not at hle
      rw [← hh_one]
      exact hh_antitone ⟨le_of_lt hle, le_of_lt hc.2⟩
        ⟨by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num), le_rfl⟩ (le_of_lt hc.2)
  have hrb_deriv : ∀ c ∈ Ioo (0 : ℝ) 1,
      HasDerivAt ratioBound (2 * h c / (c * (1 - c) ^ 3)) c := by
    intro c hc
    have hc0 : 0 < c := hc.1
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hnum : HasDerivAt (fun x : ℝ => 2 * Real.log (1 / x)) (-2 / c) c := by
      have heq : (fun x : ℝ => 2 * Real.log (1 / x)) =ᶠ[𝓝 c] (fun x : ℝ => -2 * Real.log x) := by
        filter_upwards [Ioi_mem_nhds hc0] with x hx
        rw [Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub]
        ring
      have hd : HasDerivAt (fun x : ℝ => -2 * Real.log x) (-2 * c⁻¹) c :=
        (Real.hasDerivAt_log hc0.ne').const_mul (-2)
      have hnum' := hd.congr_of_eventuallyEq heq
      have hv : -2 * c⁻¹ = -2 / c := by ring
      rwa [hv] at hnum'
    have hden : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - c)) c := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) c :=
        (hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)
      have h2 := h1.pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 - c) ^ (2 - 1) * (0 - 1) = -2 * (1 - c) := by
        simp [pow_one]
      rwa [hv] at h2
    have hdiv : HasDerivAt ratioBound
        ((-2 / c * (1 - c) ^ 2 - 2 * Real.log (1 / c) * (-2 * (1 - c))) / ((1 - c) ^ 2) ^ 2) c :=
      hnum.div hden (pow_ne_zero 2 hc1.ne')
    have hv : (-2 / c * (1 - c) ^ 2 - 2 * Real.log (1 / c) * (-2 * (1 - c))) / ((1 - c) ^ 2) ^ 2 =
        2 * h c / (c * (1 - c) ^ 3) := by
      simp only [h]
      rw [Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub]
      field_simp [hc0.ne', hc1.ne']
      ring
    rwa [hv] at hdiv
  have hrb_cont : ContinuousOn ratioBound (Ioo 0 1) := by
    intro c hc
    exact (hrb_deriv c hc).continuousAt.continuousWithinAt
  have hmin : IsMinOn ratioBound (Ioo (0 : ℝ) 1) cStar := by
    intro c hc
    change ratioBound cStar ≤ ratioBound c
    by_cases hle : c ≤ cStar
    · have hanti : AntitoneOn ratioBound (Ioc 0 cStar) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 cStar)
          (hrb_cont.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hcStar_lt1⟩)
        · intro x hx
          rw [interior_Ioc] at hx
          exact (hrb_deriv x ⟨hx.1, lt_trans hx.2 hcStar_lt1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          have hxmem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hcStar_lt1⟩
          rw [(hrb_deriv x hxmem).deriv]
          have hnum : 2 * h x ≤ 0 := by linarith [hh_nonpos_left x ⟨hx.1, hx.2.le⟩]
          have hden : 0 < x * (1 - x) ^ 3 := mul_pos hx.1 (pow_pos (by linarith [hxmem.2]) 3)
          exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
      exact hanti ⟨hc.1, hle⟩ ⟨hcStar_pos, le_rfl⟩ hle
    · push Not at hle
      have hmono : MonotoneOn ratioBound (Ico cStar 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico cStar 1)
          (hrb_cont.mono fun x hx => ⟨lt_of_lt_of_le hcStar_pos hx.1, hx.2⟩)
        · intro x hx
          rw [interior_Ico] at hx
          exact (hrb_deriv x ⟨lt_trans hcStar_pos hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          have hxmem : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hcStar_pos hx.1, hx.2⟩
          rw [(hrb_deriv x hxmem).deriv]
          have hnum : 0 ≤ 2 * h x := by linarith [hh_nonneg_right x ⟨hx.1.le, hx.2⟩]
          have hden : 0 < x * (1 - x) ^ 3 := mul_pos hxmem.1 (pow_pos (by linarith [hx.2]) 3)
          exact div_nonneg hnum hden.le
      exact hmono ⟨le_rfl, hcStar_lt1⟩ ⟨hle.le, hc.2⟩ hle.le
  -- Step 3: Numerical bounds via log((1+t)/(1-t)) series
  have hlog_4_3_lo : (0.2876817 : ℝ) < Real.log (4 / 3) := by
    have h := log_gt_one_lower (show (1 : ℝ) < 4 / 3 by norm_num)
    dsimp only at h
    linarith [show (0.2876817 : ℝ) < 2 * (((4 / 3 : ℝ) - 1) / (4 / 3 + 1) +
        (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 3 / 3 +
        (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 5 / 5) by norm_num]
  have hlog_4_3_hi : Real.log (4 / 3) < (0.287683 : ℝ) := by
    have h := log_gt_one_upper (show (1 : ℝ) < 4 / 3 by norm_num)
    dsimp only at h
    linarith [show 2 * (((4 / 3 : ℝ) - 1) / (4 / 3 + 1) +
        (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 3 / 3 +
        (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 5 / 5 +
        (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 7 /
          (7 * (1 - (((4 / 3 : ℝ) - 1) / (4 / 3 + 1)) ^ 2))) < (0.287683 : ℝ) by norm_num]
  -- 3a. 0.284 < cStar via h(0.284) < 0
  have h_0284_lt : (0.284 : ℝ) < cStar := by
    have hfac : (1 : ℝ) / 0.284 = (4 / 3 : ℝ) ^ 4 * (10125 / 9088 : ℝ) := by norm_num
    have hlog_rem : Real.log (10125 / 9088 : ℝ) < 0.10806 := by
      have h := log_gt_one_upper (show (1 : ℝ) < 10125 / 9088 by norm_num)
      dsimp only at h
      linarith [show 2 * (((10125 / 9088 : ℝ) - 1) / (10125 / 9088 + 1) +
          (((10125 / 9088 : ℝ) - 1) / (10125 / 9088 + 1)) ^ 3 / 3 +
          (((10125 / 9088 : ℝ) - 1) / (10125 / 9088 + 1)) ^ 5 / 5 +
          (((10125 / 9088 : ℝ) - 1) / (10125 / 9088 + 1)) ^ 7 /
            (7 * (1 - (((10125 / 9088 : ℝ) - 1) / (10125 / 9088 + 1)) ^ 2))) <
          (0.10806 : ℝ) by norm_num]
    have hlog_0284 : Real.log (1 / 0.284 : ℝ) < 1.2588 := by
      rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have hh_neg : h 0.284 < h cStar := by
      rw [hh_cStar]
      simp only [h]
      have hneg : Real.log (0.284 : ℝ) = -Real.log (1 / 0.284 : ℝ) := by
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
      rw [hneg]
      linarith
    have h0284_le : (0.284 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [hexp_half]; exact hsqe_lt2
      have hinv : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) hhalf
      linarith
    by_contra hge
    push Not at hge
    have hle := hh_strictMono.monotoneOn ⟨hcStar_pos, hcStar_le_emhalf⟩
      ⟨by norm_num, h0284_le⟩ hge
    linarith
  -- 3b. cStar < 0.2847 via h(0.2847) > 0 (implies cStar < 0.285 and 4.91 < voBound)
  have hcStar_lt_02847 : cStar < (0.2847 : ℝ) := by
    have hfac : (1 : ℝ) / 0.2847 = (4 / 3 : ℝ) ^ 4 * (16875 / 15184 : ℝ) := by norm_num
    have hlog_rem : (0.105589 : ℝ) < Real.log (16875 / 15184 : ℝ) := by
      have h := log_gt_one_lower (show (1 : ℝ) < 16875 / 15184 by norm_num)
      dsimp only at h
      linarith [show (0.105589 : ℝ) < 2 * (((16875 / 15184 : ℝ) - 1) / (16875 / 15184 + 1) +
          (((16875 / 15184 : ℝ) - 1) / (16875 / 15184 + 1)) ^ 3 / 3 +
          (((16875 / 15184 : ℝ) - 1) / (16875 / 15184 + 1)) ^ 5 / 5) by norm_num]
    have hlog_02847 : (1.256315 : ℝ) < Real.log (1 / 0.2847 : ℝ) := by
      rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have hh_pos : h cStar < h 0.2847 := by
      rw [hh_cStar]
      simp only [h]
      have hneg : Real.log (0.2847 : ℝ) = -Real.log (1 / 0.2847 : ℝ) := by
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
      rw [hneg]
      linarith
    have h02847_le : (0.2847 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [hexp_half]; exact hsqe_lt2
      have hinv : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) hhalf
      linarith
    by_contra hge
    push Not at hge
    have hle := hh_strictMono.monotoneOn ⟨by norm_num, h02847_le⟩
      ⟨hcStar_pos, hcStar_le_emhalf⟩ hge
    linarith
  have hcStar_lt_0285 : cStar < (0.285 : ℝ) := lt_trans hcStar_lt_02847 (by norm_num)
  have hvoBound_gt : (4.91 : ℝ) < voBound := by
    rw [hvoBound_inv]
    have hprod_pos : 0 < cStar * (1 - cStar) := mul_pos hcStar_pos (by linarith)
    have hprod_lt : cStar * (1 - cStar) < 0.2847 * (1 - 0.2847) := by
      nlinarith
    rw [lt_div_iff₀ hprod_pos]
    nlinarith
  -- 3c. voBound < 4.911 via voBound = ratioBound cStar ≤ ratioBound 0.285 < 4.911
  have hvoBound_lt : voBound < (4.911 : ℝ) := by
    have hle_0285 : voBound ≤ ratioBound 0.285 := by
      rw [← hratio_eq]
      exact hmin ⟨by norm_num, by norm_num⟩
    have hfac : (1 : ℝ) / 0.285 = (4 / 3 : ℝ) ^ 4 * (675 / 608 : ℝ) := by norm_num
    have hlog_rem : Real.log (675 / 608 : ℝ) < 0.10454 := by
      have h := log_gt_one_upper (show (1 : ℝ) < 675 / 608 by norm_num)
      dsimp only at h
      linarith [show 2 * (((675 / 608 : ℝ) - 1) / (675 / 608 + 1) +
          (((675 / 608 : ℝ) - 1) / (675 / 608 + 1)) ^ 3 / 3 +
          (((675 / 608 : ℝ) - 1) / (675 / 608 + 1)) ^ 5 / 5 +
          (((675 / 608 : ℝ) - 1) / (675 / 608 + 1)) ^ 7 /
            (7 * (1 - (((675 / 608 : ℝ) - 1) / (675 / 608 + 1)) ^ 2))) <
          (0.10454 : ℝ) by norm_num]
    have hlog_0285 : Real.log (1 / 0.285 : ℝ) < 1.25528 := by
      rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have hrb_lt : ratioBound 0.285 < 4.911 := by
      unfold ratioBound
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < (1 - 0.285) ^ 2)]
      linarith
    exact lt_of_le_of_lt hle_0285 hrb_lt
  exact ⟨hcStar_mem, hmin, hratio_eq, h_0284_lt, hcStar_lt_0285, hvoBound_gt, hvoBound_lt⟩
