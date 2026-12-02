-- Prove2me | solution 1 for BOLDSelect.Balance.limit_alloc_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:53:47.992289+00:00
-- url     : https://prove2.me/submissions/b8c969db-0408-4082-97ad-becb0e24856f

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma o7_rateE_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (h : rateI Fam x u θ ≠ ⊤) :
    rateE Fam x u θ = ENNReal.ofReal (rateI Fam x u θ).toReal := by
  have hb : rateI Fam x u θ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x u θ hP))
  unfold rateE
  conv_lhs => rw [← EReal.coe_toReal h hb]
  rfl

lemma o7_R_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) : 0 ≤ (rateI Fam x u θ).toReal :=
  EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)

lemma o7_R_contAt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hfin : rateI Fam x u θ ≠ ⊤)
    (hc : ContinuousAt (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (u, θ)) :
    ContinuousAt (fun p : ℝ × ℝ => (rateI Fam x p.1 p.2).toReal) (u, θ) := by
  have hb : rateI Fam x u θ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x u θ hP))
  have hmem : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 (rateI Fam x u θ) :=
    (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp [hb, hfin])
  have h1 : ContinuousAt EReal.toReal ((fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (u, θ)) :=
    EReal.continuousOn_toReal.continuousAt hmem
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (x := (u, θ)) h1 hc

lemma o7_convex_min (F : ℝ → ℝ) (lo hi u : ℝ) (hF : ConvexOn ℝ (Icc lo hi) F)
    (hu : u ∈ Icc lo hi) (hd : HasDerivAt F 0 u) : ∀ v ∈ Icc lo hi, F u ≤ F v := by
  intro v hv
  rcases lt_trichotomy u v with h | h | h
  · have := hF.le_slope_of_hasDerivAt hu hv h hd
    rw [slope_def_field] at this
    have hpos : 0 < v - u := sub_pos.2 h
    rw [le_div_iff₀ hpos] at this
    linarith
  · rw [h]
  · have := hF.slope_le_of_hasDerivAt hv hu h hd
    rw [slope_def_field] at this
    have hpos : 0 < u - v := sub_pos.2 h
    rw [div_le_iff₀ hpos] at this
    linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hα1 : ∑ x, α x = 1)
    (hN : ∀ x, Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 (α x)))
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hb : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (hr : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1)) :
    ∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by
  set R : Fin M → ℝ → ℝ → ℝ := fun x v t => (rateI Fam x v t).toReal with hR
  have hμΘ : ∀ x, μ x ∈ Θ x := fun x => (hΘ.1 x).2.2.1 ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hμH : ∀ x, μ x ∈ Icc (a x) (b x) := fun x => ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hfinE : ∀ z (p : ℝ × ℝ), p ∈ effDom Fam z → rateI Fam z p.1 p.2 ≠ ⊤ :=
    fun z p hp => interior_subset hp
  have hμle : ∀ x, μ x ≤ μ xstar := fun x => by
    by_cases hx : x = xstar
    · rw [hx]
    · exact (hxstar x hx).le
  have hθΘ : ∀ᶠ n in atTop, ∀ x, θ n x ∈ Θ x := by
    rw [eventually_all]; intro x
    exact (hθ x) (((hΘ.1 x).1).mem_nhds (hμΘ x))
  have hord : ∀ᶠ n in atTop, ∀ x, x ≠ xstar → θ n x < θ n xstar := by
    rw [eventually_all]; intro x
    by_cases hx : x = xstar
    · exact Eventually.of_forall fun _ h => absurd hx h
    have ht : Tendsto (fun n => θ n xstar - θ n x) atTop (𝓝 (μ xstar - μ x)) :=
      (hθ xstar).sub (hθ x)
    filter_upwards [ht (lt_mem_nhds (sub_pos.2 (hxstar x hx)))] with n hn _
    linarith [show (0:ℝ) < θ n xstar - θ n x from hn]
  have hnear : ∀ᶠ n in atTop, ∀ x, μ x - 1 < θ n x ∧ θ n x < μ x + 1 := by
    rw [eventually_all]; intro x
    exact (hθ x) (Ioo_mem_nhds (by linarith : μ x - 1 < μ x) (by linarith : μ x < μ x + 1))
  set u : ℕ → Fin M → ℝ := fun n x => root Fam (N n) (θ n) xstar x with hu
  have hspec : ∀ᶠ n in atTop, ∀ x, u n x ∈ uIcc (θ n xstar) (θ n x) ∧
      (N n xstar : ℝ) * rateD Fam xstar (u n x) (θ n xstar) +
        (N n x : ℝ) * rateD Fam x (u n x) (θ n x) = 0 := by
    filter_upwards [hθΘ] with n hn x
    exact root_spec Fam (N n) (θ n) xstar x (hFam _ _) (hΘ.2.1 _ _ (hn xstar)).1
      (hΘ.2.1 _ _ (hn xstar)).2 (hFam _ _) (hΘ.2.1 _ _ (hn x)).1 (hΘ.2.1 _ _ (hn x)).2
      (fun v hv => hΘ.2.2 xstar x _ (hn xstar) _ (hn x) v hv)
      (fun v hv => hΘ.2.2 x xstar _ (hn x) _ (hn xstar) v (by rw [Set.uIcc_comm]; exact hv))
  -- a convergent subsequence of the roots
  set s : Set (Fin M → ℝ) := Set.pi univ (fun x => Icc (μ x - 1) (μ xstar + 1)) with hs
  have hsc : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hus : ∀ᶠ n in atTop, u n ∈ s := by
    filter_upwards [hspec, hnear] with n h1 h3
    intro x _
    have hm := (h1 x).1
    have e1 := h3 x; have e2 := h3 xstar; have e3 := hμle x
    rcases Set.mem_uIcc.1 hm with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨uL, -, φ, hφ, hφt⟩ := hsc.tendsto_subseq' hus.frequently
  have hφa : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have huφ : ∀ x, Tendsto (fun k => u (φ k) x) atTop (𝓝 (uL x)) := fun x =>
    (continuous_apply x).continuousAt.tendsto.comp hφt
  have hθφ : ∀ x, Tendsto (fun k => θ (φ k) x) atTop (𝓝 (μ x)) := fun x => (hθ x).comp hφa
  have hNφ : ∀ x, Tendsto (fun k => (N (φ k) x : ℝ) / (φ k : ℕ)) atTop (𝓝 (α x)) := fun x =>
    (hN x).comp hφa
  have huLI : ∀ x, x ≠ xstar → uL x ∈ Icc (μ x) (μ xstar) := by
    intro x hx
    have hev := hφa.eventually (hspec.and hord)
    constructor
    · refine le_of_tendsto_of_tendsto (hθφ x) (huφ x) ?_
      filter_upwards [hev] with k hk
      have hm := (hk.1 x).1
      rw [Set.uIcc_of_ge (hk.2 x hx).le] at hm
      exact hm.1
    · refine le_of_tendsto_of_tendsto (huφ x) (hθφ xstar) ?_
      filter_upwards [hev] with k hk
      have hm := (hk.1 x).1
      rw [Set.uIcc_of_ge (hk.2 x hx).le] at hm
      exact hm.2
  have hd1 : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar), (v, μ xstar) ∈ effDom Fam xstar :=
    fun x hx v hv => hΘ.2.2 xstar x _ (hμΘ xstar) _ (hμΘ x) _
      (by rw [Set.uIcc_of_ge (hxstar x hx).le]; exact hv)
  have hd2 : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar), (v, μ x) ∈ effDom Fam x :=
    fun x hx v hv => hΘ.2.2 x xstar _ (hμΘ x) _ (hμΘ xstar) _
      (by rw [Set.uIcc_of_le (hxstar x hx).le]; exact hv)
  have hfin1 : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar), rateI Fam xstar v (μ xstar) ≠ ⊤ :=
    fun x hx v hv => hfinE _ _ (hd1 x hx v hv)
  have hfin2 : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar), rateI Fam x v (μ x) ≠ ⊤ :=
    fun x hx v hv => hfinE _ _ (hd2 x hx v hv)
  -- limit of the root equation
  have hDlim : ∀ x, x ≠ xstar →
      α xstar * rateD Fam xstar (uL x) (μ xstar) + α x * rateD Fam x (uL x) (μ x) = 0 := by
    intro x hx
    have hc1 : ContinuousAt (fun p : ℝ × ℝ => rateD Fam xstar p.1 p.2) (uL x, μ xstar) :=
      ((hA2 xstar).1 (μ xstar) (hμH xstar) (uL x) (hd1 x hx _ (huLI x hx))).2
    have hc2 : ContinuousAt (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) (uL x, μ x) :=
      ((hA2 x).1 (μ x) (hμH x) (uL x) (hd2 x hx _ (huLI x hx))).2
    have t1 : Tendsto (fun k => rateD Fam xstar (u (φ k) x) (θ (φ k) xstar)) atTop
        (𝓝 (rateD Fam xstar (uL x) (μ xstar))) :=
      Tendsto.comp (f := fun k => (u (φ k) x, θ (φ k) xstar))
        (g := fun p : ℝ × ℝ => rateD Fam xstar p.1 p.2) hc1.tendsto
        ((huφ x).prodMk_nhds (hθφ xstar))
    have t2 : Tendsto (fun k => rateD Fam x (u (φ k) x) (θ (φ k) x)) atTop
        (𝓝 (rateD Fam x (uL x) (μ x))) :=
      Tendsto.comp (f := fun k => (u (φ k) x, θ (φ k) x))
        (g := fun p : ℝ × ℝ => rateD Fam x p.1 p.2) hc2.tendsto
        ((huφ x).prodMk_nhds (hθφ x))
    have hlim := ((hNφ xstar).mul t1).add ((hNφ x).mul t2)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφa.eventually hspec] with k hk
    have := (hk x).2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, zero_div]
  -- convexity and the minimiser
  have hconv : ∀ x, x ≠ xstar → ConvexOn ℝ (Icc (μ x) (μ xstar))
      (fun v => α xstar * R xstar v (μ xstar) + α x * R x v (μ x)) := by
    intro x hx
    have c1 := rateI_toReal_convexOn Fam xstar (μ xstar) (hFam _ _) (Icc (μ x) (μ xstar))
      (convex_Icc _ _) (hfin1 x hx)
    have c2 := rateI_toReal_convexOn Fam x (μ x) (hFam _ _) (Icc (μ x) (μ xstar))
      (convex_Icc _ _) (hfin2 x hx)
    have := (ConvexOn.smul (hα xstar).le c1).add (ConvexOn.smul (hα x).le c2)
    exact this
  have hderiv : ∀ x, x ≠ xstar → HasDerivAt
      (fun v => α xstar * R xstar v (μ xstar) + α x * R x v (μ x)) 0 (uL x) := by
    intro x hx
    have d1 := (rateI_differentiableAt_of_mem_effDom Fam xstar (uL x) (μ xstar) (hFam _ _)
      (hd1 x hx _ (huLI x hx))).hasDerivAt
    have d2 := (rateI_differentiableAt_of_mem_effDom Fam x (uL x) (μ x) (hFam _ _)
      (hd2 x hx _ (huLI x hx))).hasDerivAt
    have := (d1.const_mul (α xstar)).add (d2.const_mul (α x))
    have h0 := hDlim x hx
    unfold rateD at h0
    rw [h0] at this
    exact this
  have hminR : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
      α xstar * R xstar (uL x) (μ xstar) + α x * R x (uL x) (μ x) ≤
        α xstar * R xstar v (μ xstar) + α x * R x v (μ x) :=
    fun x hx => o7_convex_min _ _ _ _ (hconv x hx) (huLI x hx) (hderiv x hx)
  -- the minimiser is not the mean of `x`, so the rate there is positive
  have hne : ∀ x, x ≠ xstar → uL x ≠ μ x := by
    intro x hx heq
    have h0 := hDlim x hx
    rw [heq, rateD_self_eq_zero Fam x (μ x) (hFam _ _) (hΘ.2.1 x _ (hμΘ x)).1
      (hΘ.2.1 x _ (hμΘ x)).2, mul_zero, add_zero] at h0
    have hD0 : rateD Fam xstar (μ x) (μ xstar) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (hα xstar).ne'
    obtain ⟨c, hc, hcl⟩ := hA1 xstar ((μ xstar - μ x) / 2) (by linarith [hxstar x hx])
    have hdom : (μ x, μ xstar) ∈ effDom Fam xstar :=
      hd1 x hx _ ⟨le_rfl, (hxstar x hx).le⟩
    have := (hcl (μ xstar) (hμH xstar) (μ x)
      (by rw [abs_of_neg (by linarith [hxstar x hx])]; linarith [hxstar x hx])).2 hdom
    rw [hD0, abs_zero] at this
    linarith
  have hRpos : ∀ x, x ≠ xstar → 0 < R x (uL x) (μ x) := by
    intro x hx
    have hd : 0 < |uL x - μ x| := abs_pos.2 (sub_ne_zero.2 (hne x hx))
    obtain ⟨c, hc, hcl⟩ := hA1 x (|uL x - μ x| / 2) (by linarith)
    have h1 := (hcl (μ x) (hμH x) (uL x) (by linarith)).1
    have hfin := hfin2 x hx _ (huLI x hx)
    have hb : rateI Fam x (uL x) (μ x) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x _ _ (hFam _ _)))
    rw [← EReal.coe_toReal hfin hb] at h1
    have := EReal.coe_le_coe_iff.1 h1
    show 0 < (rateI Fam x (uL x) (μ x)).toReal
    linarith
  -- continuity of the real rates at the limit points
  have tR1 : ∀ x, x ≠ xstar → Tendsto (fun k => R xstar (u (φ k) x) (θ (φ k) xstar)) atTop
      (𝓝 (R xstar (uL x) (μ xstar))) := by
    intro x hx
    have hc := o7_R_contAt Fam xstar (uL x) (μ xstar) (hFam _ _) (hfin1 x hx _ (huLI x hx))
      ((hA2 xstar).1 (μ xstar) (hμH xstar) (uL x) (hd1 x hx _ (huLI x hx))).1
    exact Tendsto.comp (f := fun k => (u (φ k) x, θ (φ k) xstar))
      (g := fun p : ℝ × ℝ => (rateI Fam xstar p.1 p.2).toReal) hc.tendsto
      ((huφ x).prodMk_nhds (hθφ xstar))
  have tR2 : ∀ x, x ≠ xstar → Tendsto (fun k => R x (u (φ k) x) (θ (φ k) x)) atTop
      (𝓝 (R x (uL x) (μ x))) := by
    intro x hx
    have hc := o7_R_contAt Fam x (uL x) (μ x) (hFam _ _) (hfin2 x hx _ (huLI x hx))
      ((hA2 x).1 (μ x) (hμH x) (uL x) (hd2 x hx _ (huLI x hx))).1
    exact Tendsto.comp (f := fun k => (u (φ k) x, θ (φ k) x))
      (g := fun p : ℝ × ℝ => (rateI Fam x p.1 p.2).toReal) hc.tendsto
      ((huφ x).prodMk_nhds (hθφ x))
  have hfinφ : ∀ᶠ k in atTop, ∀ x, rateI Fam xstar (u (φ k) x) (θ (φ k) xstar) ≠ ⊤ ∧
      rateI Fam x (u (φ k) x) (θ (φ k) x) ≠ ⊤ := by
    filter_upwards [hφa.eventually hspec, hφa.eventually hθΘ] with k hk hk2 x
    exact ⟨hfinE _ _ (hΘ.2.2 xstar x _ (hk2 xstar) _ (hk2 x) _ (hk x).1),
      hfinE _ _ (hΘ.2.2 x xstar _ (hk2 x) _ (hk2 xstar) _ (by rw [Set.uIcc_comm]; exact (hk x).1))⟩
  have hposall : ∀ᶠ k in atTop, ∀ x, x ≠ xstar → 0 < R x (u (φ k) x) (θ (φ k) x) := by
    rw [eventually_all]; intro x
    by_cases hx : x = xstar
    · exact Eventually.of_forall fun _ h => absurd hx h
    · exact ((tR2 x hx).eventually (lt_mem_nhds (hRpos x hx))).mono fun _ h _ => h
  -- total balance (5) at the limit
  have h5R : ∑ x ∈ univ.erase xstar, R xstar (uL x) (μ xstar) / R x (uL x) (μ x) = 1 := by
    have hlim : Tendsto (fun k => ENNReal.ofReal (∑ x ∈ univ.erase xstar,
        R xstar (u (φ k) x) (θ (φ k) xstar) / R x (u (φ k) x) (θ (φ k) x))) atTop
        (𝓝 (ENNReal.ofReal (∑ x ∈ univ.erase xstar, R xstar (uL x) (μ xstar) / R x (uL x) (μ x)))) :=
      ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun x hx =>
        (tR1 x (Finset.ne_of_mem_erase hx)).div (tR2 x (Finset.ne_of_mem_erase hx))
          (hRpos x (Finset.ne_of_mem_erase hx)).ne')
    have hb' : Tendsto (fun k => ENNReal.ofReal (∑ x ∈ univ.erase xstar,
        R xstar (u (φ k) x) (θ (φ k) xstar) / R x (u (φ k) x) (θ (φ k) x))) atTop (𝓝 1) := by
      refine (hb.comp hφa).congr' ?_
      filter_upwards [hfinφ, hposall] with k hk hk2
      simp only [Function.comp_apply, balanceSum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (o7_R_nonneg Fam _ _ _ (hFam _ _))
        (o7_R_nonneg Fam _ _ _ (hFam _ _)))]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [o7_rateE_eq Fam xstar _ _ (hFam _ _) (hk x).1, o7_rateE_eq Fam x _ _ (hFam _ _) (hk x).2,
        ENNReal.ofReal_div_of_pos (hk2 x (Finset.ne_of_mem_erase hx))]
    exact ENNReal.ofReal_eq_one.1 (tendsto_nhds_unique hlim hb')
  -- the infimum (4) as a real number
  have hval : ∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
      ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x) =
      ENNReal.ofReal (α xstar * R xstar v (μ xstar) + α x * R x v (μ x)) := by
    intro x hx v hv
    rw [o7_rateE_eq Fam xstar v _ (hFam _ _) (hfin1 x hx v hv),
      o7_rateE_eq Fam x v _ (hFam _ _) (hfin2 x hx v hv),
      ← ENNReal.ofReal_mul (hα xstar).le, ← ENNReal.ofReal_mul (hα x).le,
      ← ENNReal.ofReal_add (mul_nonneg (hα xstar).le (o7_R_nonneg Fam _ _ _ (hFam _ _)))
        (mul_nonneg (hα x).le (o7_R_nonneg Fam _ _ _ (hFam _ _)))]
  have hF : ∀ x, x ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      ENNReal.ofReal (α xstar * R xstar (uL x) (μ xstar) + α x * R x (uL x) (μ x)) := by
    intro x hx
    apply le_antisymm
    · rw [← hval x hx _ (huLI x hx)]
      exact iInf₂_le _ (huLI x hx)
    · refine le_iInf₂ fun v hv => ?_
      rw [hval x hx v hv]
      exact ENNReal.ofReal_le_ofReal (hminR x hx v hv)
  have hFpos : ∀ x, x ≠ xstar → 0 < α xstar * R xstar (uL x) (μ xstar) + α x * R x (uL x) (μ x) :=
    fun x hx => add_pos_of_nonneg_of_pos (mul_nonneg (hα xstar).le
      (o7_R_nonneg Fam _ _ _ (hFam _ _))) (mul_pos (hα x) (hRpos x hx))
  -- individual balance (6) at the limit
  have h6R : ∀ y z, y ≠ xstar → z ≠ xstar →
      α xstar * R xstar (uL y) (μ xstar) + α y * R y (uL y) (μ y) =
        α xstar * R xstar (uL z) (μ xstar) + α z * R z (uL z) (μ z) := by
    intro y z hy hz
    set g : Fin M → ℕ → ℝ := fun x k => (N (φ k) xstar : ℝ) * R xstar (u (φ k) x) (θ (φ k) xstar)
      + (N (φ k) x : ℝ) * R x (u (φ k) x) (θ (φ k) x) with hg
    have tg : ∀ x, x ≠ xstar → Tendsto (fun k => g x k / (φ k : ℕ)) atTop
        (𝓝 (α xstar * R xstar (uL x) (μ xstar) + α x * R x (uL x) (μ x))) := by
      intro x hx
      refine (((hNφ xstar).mul (tR1 x hx)).add ((hNφ x).mul (tR2 x hx))).congr' ?_
      filter_upwards with k
      simp only [hg]
      rw [add_div, mul_div_right_comm, mul_div_right_comm]
    have hgz : ∀ᶠ k in atTop, 0 < g z k := by
      filter_upwards [(tg z hz).eventually (lt_mem_nhds (hFpos z hz)),
        hφa.eventually (eventually_gt_atTop 0)] with k hk hk0
      have hk0' : (0 : ℝ) < (φ k : ℕ) := by exact_mod_cast hk0
      exact (div_pos_iff_of_pos_right hk0').1 hk
    have hlim : Tendsto (fun k => ENNReal.ofReal ((g y k / (φ k : ℕ)) / (g z k / (φ k : ℕ))))
        atTop (𝓝 (ENNReal.ofReal ((α xstar * R xstar (uL y) (μ xstar) + α y * R y (uL y) (μ y)) /
          (α xstar * R xstar (uL z) (μ xstar) + α z * R z (uL z) (μ z))))) :=
      ENNReal.tendsto_ofReal ((tg y hy).div (tg z hz) (hFpos z hz).ne')
    have hr' : Tendsto (fun k => ENNReal.ofReal ((g y k / (φ k : ℕ)) / (g z k / (φ k : ℕ))))
        atTop (𝓝 1) := by
      refine ((hr y z hy hz).comp hφa).congr' ?_
      filter_upwards [hfinφ, hgz, hφa.eventually (eventually_gt_atTop 0)] with k hk hgk hk0
      have hk0' : (0 : ℝ) < (φ k : ℕ) := by exact_mod_cast hk0
      have e : ∀ (n : ℕ) (r : ℝ), 0 ≤ r →
          (n : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal ((n : ℝ) * r) := fun n r hr => by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      simp only [Function.comp_apply, gammaRate]
      rw [o7_rateE_eq Fam xstar _ _ (hFam _ _) (hk y).1, o7_rateE_eq Fam y _ _ (hFam _ _) (hk y).2,
        o7_rateE_eq Fam xstar _ _ (hFam _ _) (hk z).1, o7_rateE_eq Fam z _ _ (hFam _ _) (hk z).2,
        e _ _ (o7_R_nonneg Fam _ _ _ (hFam _ _)), e _ _ (o7_R_nonneg Fam _ _ _ (hFam _ _)),
        e _ _ (o7_R_nonneg Fam _ _ _ (hFam _ _)), e _ _ (o7_R_nonneg Fam _ _ _ (hFam _ _)),
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (o7_R_nonneg Fam _ _ _ (hFam _ _)))
          (mul_nonneg (Nat.cast_nonneg _) (o7_R_nonneg Fam _ _ _ (hFam _ _))),
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (o7_R_nonneg Fam _ _ _ (hFam _ _)))
          (mul_nonneg (Nat.cast_nonneg _) (o7_R_nonneg Fam _ _ _ (hFam _ _))),
        ← ENNReal.ofReal_div_of_pos hgk, div_div_div_cancel_right₀ hk0'.ne']
    have := tendsto_nhds_unique hlim hr'
    exact (div_eq_one_iff_eq (hFpos z hz).ne').1 (ENNReal.ofReal_eq_one.1 this)
  -- conclude with the sufficiency of (5)–(6)
  intro β hβ hβ1 x hx
  refine balance_conditions_optimal Fam μ xstar α (fun x => (hα x).le) hα1 uL huLI
    (fun x hx v hv => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ (fun x y hx hy => ?_)
    β hβ hβ1 x hx
  · rw [hval x hx _ (huLI x hx), hval x hx v hv]
    exact ENNReal.ofReal_le_ofReal (hminR x hx v hv)
  · rw [o7_rateE_eq Fam x _ _ (hFam _ _) (hfin2 x hx _ (huLI x hx))]
    exact ENNReal.ofReal_pos.2 (hRpos x hx)
  · rw [o7_rateE_eq Fam x _ _ (hFam _ _) (hfin2 x hx _ (huLI x hx)),
      o7_rateE_eq Fam xstar _ _ (hFam _ _) (hfin1 x hx _ (huLI x hx))]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  · have : ∀ x ∈ univ.erase xstar, rateE Fam xstar (uL x) (μ xstar) / rateE Fam x (uL x) (μ x) =
        ENNReal.ofReal (R xstar (uL x) (μ xstar) / R x (uL x) (μ x)) := by
      intro x hx
      have hx' := Finset.ne_of_mem_erase hx
      rw [o7_rateE_eq Fam x _ _ (hFam _ _) (hfin2 x hx' _ (huLI x hx')),
        o7_rateE_eq Fam xstar _ _ (hFam _ _) (hfin1 x hx' _ (huLI x hx')),
        ENNReal.ofReal_div_of_pos (hRpos x hx')]
    rw [Finset.sum_congr rfl this, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg
      (o7_R_nonneg Fam _ _ _ (hFam _ _)) (o7_R_nonneg Fam _ _ _ (hFam _ _))), h5R,
      ENNReal.ofReal_one]
  · rw [hF x hx, hF y hy, h6R x y hx hy]


