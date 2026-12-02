-- Prove2me | solution 1 for BOLDSelect.Balance.general_optimal_total_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:18:59.061309+00:00
-- url     : https://prove2.me/submissions/7f33584f-ead3-4ad2-8d4d-e8b8575a3d9e

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- The real-valued rate `I_w(v; μ_w)`. -/
noncomputable def uR {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (w : Fin M) (v : ℝ) :
    ℝ := (rateI Fam w v (μ w)).toReal

/-- The objective in (4): `γ_{x*} I_{x*}(v) + γ_w I_w(v)`. -/
noncomputable def uF {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (γ : Fin M → ℝ) (w : Fin M) (v : ℝ) : ℝ :=
  γ xstar * uR Fam μ xstar v + γ w * uR Fam μ w v

/-- The pairwise rate (4) as a real infimum. -/
noncomputable def uG {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (γ : Fin M → ℝ) (w : Fin M) : ℝ :=
  sInf (uF Fam μ xstar γ w '' Icc (μ w) (μ xstar))

lemma u9_rateE_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (h : rateI Fam x u θ ≠ ⊤) :
    rateE Fam x u θ = ENNReal.ofReal (rateI Fam x u θ).toReal := by
  have hb : rateI Fam x u θ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam x u θ hP))
  unfold rateE
  conv_lhs => rw [← EReal.coe_toReal h hb]
  rfl

/-- Basic facts on the pair `(xstar, w)` on `[μ_w, μ_{x*}]`. -/
lemma u9_basic {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) :
    (∀ v ∈ Icc (μ w) (μ xstar), rateI Fam xstar v (μ xstar) ≠ ⊤ ∧ rateI Fam w v (μ w) ≠ ⊤) ∧
    ContinuousOn (uR Fam μ xstar) (Icc (μ w) (μ xstar)) ∧
    ContinuousOn (uR Fam μ w) (Icc (μ w) (μ xstar)) ∧
    (∀ v ∈ Icc (μ w) (μ xstar), HasDerivAt (uR Fam μ xstar) (rateD Fam xstar v (μ xstar)) v ∧
      HasDerivAt (uR Fam μ w) (rateD Fam w v (μ w)) v) ∧
    ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ xstar) ∧
    ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ w) ∧
    (∀ v, 0 ≤ uR Fam μ xstar v ∧ 0 ≤ uR Fam μ w v) ∧
    rateD Fam xstar (μ w) (μ xstar) < 0 ∧ 0 < rateD Fam w (μ xstar) (μ w) ∧
    rateD Fam w (μ w) (μ w) = 0 ∧ rateD Fam xstar (μ xstar) (μ xstar) = 0 ∧
    (∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ xstar → rateD Fam xstar v (μ xstar) ≠ 0) ∧
    (∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ w → 0 < uR Fam μ w v) := by
  have hμΘ : ∀ x, μ x ∈ Θ x := fun x => (hΘ.1 x).2.2.1 ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hμH : ∀ x, μ x ∈ Icc (a x) (b x) := fun x => ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hlt := hxstar w hw
  have hd1 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ xstar) ∈ effDom Fam xstar :=
    fun v hv => hΘ.2.2 xstar w _ (hμΘ xstar) _ (hμΘ w) _ (by rw [Set.uIcc_of_ge hlt.le]; exact hv)
  have hd2 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ w) ∈ effDom Fam w :=
    fun v hv => hΘ.2.2 w xstar _ (hμΘ w) _ (hμΘ xstar) _ (by rw [Set.uIcc_of_le hlt.le]; exact hv)
  have hfin : ∀ v ∈ Icc (μ w) (μ xstar), rateI Fam xstar v (μ xstar) ≠ ⊤ ∧
      rateI Fam w v (μ w) ≠ ⊤ := fun v hv => ⟨interior_subset (hd1 v hv), interior_subset (hd2 v hv)⟩
  have hder : ∀ v ∈ Icc (μ w) (μ xstar),
      HasDerivAt (uR Fam μ xstar) (rateD Fam xstar v (μ xstar)) v ∧
      HasDerivAt (uR Fam μ w) (rateD Fam w v (μ w)) v := fun v hv =>
    ⟨(rateI_differentiableAt_of_mem_effDom Fam xstar v (μ xstar) (hFam _ _) (hd1 v hv)).hasDerivAt,
      (rateI_differentiableAt_of_mem_effDom Fam w v (μ w) (hFam _ _) (hd2 v hv)).hasDerivAt⟩
  have hc1 : ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ xstar) :=
    rateI_toReal_convexOn Fam xstar (μ xstar) (hFam _ _) _ (convex_Icc _ _) fun v hv => (hfin v hv).1
  have hc2 : ConvexOn ℝ (Icc (μ w) (μ xstar)) (uR Fam μ w) :=
    rateI_toReal_convexOn Fam w (μ w) (hFam _ _) _ (convex_Icc _ _) fun v hv => (hfin v hv).2
  have hnn : ∀ v, 0 ≤ uR Fam μ xstar v ∧ 0 ≤ uR Fam μ w v := fun v =>
    ⟨EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _)),
      EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))⟩
  have hz1 : uR Fam μ xstar (μ xstar) = 0 := by
    unfold uR
    rw [rateI_self_eq_zero Fam xstar _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ xstar)).1
      (hΘ.2.1 _ _ (hμΘ xstar)).2]; rfl
  have hz2 : uR Fam μ w (μ w) = 0 := by
    unfold uR
    rw [rateI_self_eq_zero Fam w _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ w)).1 (hΘ.2.1 _ _ (hμΘ w)).2]; rfl
  have hD0w : rateD Fam w (μ w) (μ w) = 0 :=
    rateD_self_eq_zero Fam w _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ w)).1 (hΘ.2.1 _ _ (hμΘ w)).2
  have hD0s : rateD Fam xstar (μ xstar) (μ xstar) = 0 :=
    rateD_self_eq_zero Fam xstar _ (hFam _ _) (hΘ.2.1 _ _ (hμΘ xstar)).1 (hΘ.2.1 _ _ (hμΘ xstar)).2
  have hDne : ∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ xstar → rateD Fam xstar v (μ xstar) ≠ 0 := by
    intro v hv hne h0
    have hd : 0 < |v - μ xstar| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨c, hc, hcl⟩ := hA1 xstar (|v - μ xstar| / 2) (by linarith)
    have := (hcl (μ xstar) (hμH xstar) v (by linarith)).2 (hd1 v hv)
    rw [h0, abs_zero] at this
    linarith
  have hRpos : ∀ v ∈ Icc (μ w) (μ xstar), v ≠ μ w → 0 < uR Fam μ w v := by
    intro v hv hne
    have hd : 0 < |v - μ w| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨c, hc, hcl⟩ := hA1 w (|v - μ w| / 2) (by linarith)
    have h1 := (hcl (μ w) (hμH w) v (by linarith)).1
    have hb : rateI Fam w v (μ w) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (rateI_nonneg Fam w _ _ (hFam _ _)))
    rw [← EReal.coe_toReal (hfin v hv).2 hb] at h1
    have := EReal.coe_le_coe_iff.1 h1
    show 0 < (rateI Fam w v (μ w)).toReal
    linarith
  have hDneW : rateD Fam w (μ xstar) (μ w) ≠ 0 := by
    intro h0
    have hd : 0 < |μ xstar - μ w| := abs_pos.2 (sub_ne_zero.2 hlt.ne')
    obtain ⟨c, hc, hcl⟩ := hA1 w (|μ xstar - μ w| / 2) (by linarith)
    have := (hcl (μ w) (hμH w) (μ xstar) (by linarith)).2 (hd2 _ ⟨hlt.le, le_rfl⟩)
    rw [h0, abs_zero] at this
    linarith
  have hmemL : μ w ∈ Icc (μ w) (μ xstar) := ⟨le_rfl, hlt.le⟩
  have hmemR : μ xstar ∈ Icc (μ w) (μ xstar) := ⟨hlt.le, le_rfl⟩
  have hneg : rateD Fam xstar (μ w) (μ xstar) < 0 := by
    have := hc1.le_slope_of_hasDerivAt hmemL hmemR hlt (hder _ hmemL).1
    rw [slope_def_field, hz1] at this
    have hs : (0 - uR Fam μ xstar (μ w)) / (μ xstar - μ w) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [(hnn (μ w)).1]) (by linarith)
    exact lt_of_le_of_ne (this.trans hs) (hDne _ hmemL hlt.ne)
  have hpos : 0 < rateD Fam w (μ xstar) (μ w) := by
    have := hc2.slope_le_of_hasDerivAt hmemL hmemR hlt (hder _ hmemR).2
    rw [slope_def_field, hz2] at this
    have hs : 0 ≤ (uR Fam μ w (μ xstar) - 0) / (μ xstar - μ w) :=
      div_nonneg (by linarith [(hnn (μ xstar)).2]) (by linarith)
    exact lt_of_le_of_ne (hs.trans this) (Ne.symm hDneW)
  refine ⟨hfin, ?_, ?_, hder, hc1, hc2, hnn, hneg, hpos, hD0w, hD0s, hDne, hRpos⟩
  · exact fun v hv => (hder v hv).1.continuousAt.continuousWithinAt
  · exact fun v hv => (hder v hv).2.continuousAt.continuousWithinAt

lemma u9_exists_min {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) :
    ∃ v0 ∈ Icc (μ w) (μ xstar), IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v0 := by
  obtain ⟨-, hc1, hc2, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hlt := hxstar w hw
  exact isCompact_Icc.exists_isMinOn ⟨μ w, le_rfl, hlt.le⟩
    ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2))

lemma u9_G_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (v0 : ℝ) (hv0 : v0 ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v0) :
    uG Fam μ xstar γ w = uF Fam μ xstar γ w v0 := by
  unfold uG
  exact IsLeast.csInf_eq ⟨mem_image_of_mem _ hv0, by
    rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩

lemma u9_G_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar)) :
    uG Fam μ xstar γ w ≤ uF Fam μ xstar γ w v := by
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin]
  exact hmin hv

/-- A minimiser for positive weights is interior and satisfies the first-order condition. -/
lemma u9_min_interior {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ) (h1 : 0 < γ xstar) (h2 : 0 < γ w)
    (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) v) :
    v ∈ Ioo (μ w) (μ xstar) ∧
      γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w) = 0 := by
  obtain ⟨-, -, -, hder, -, -, -, hneg, hpos, hD0w, hD0s, -, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hlt := hxstar w hw
  have hF : ∀ v ∈ Icc (μ w) (μ xstar), HasDerivAt (uF Fam μ xstar γ w)
      (γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w)) v := fun v hv =>
    ((hder v hv).1.const_mul (γ xstar)).add ((hder v hv).2.const_mul (γ w))
  have hint : v ∈ Ioo (μ w) (μ xstar) := by
    refine ⟨lt_of_le_of_ne hv.1 fun he => ?_, lt_of_le_of_ne hv.2 fun he => ?_⟩
    · -- the left endpoint is not a minimiser: negative derivative
      subst he
      have hd := hF _ hv
      rw [hD0w, mul_zero, add_zero] at hd
      have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (μ w) (s := Ioi (μ w)) fun y hy => ne_of_gt (mem_Ioi.1 hy))
      have hge : 0 ≤ γ xstar * rateD Fam xstar (μ w) (μ xstar) := by
        refine ge_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hmin ⟨hy.1.le, hy.2.le⟩)) (by linarith [hy.1])
      nlinarith
    · subst he
      have hd := hF _ hv
      rw [hD0s, mul_zero, zero_add] at hd
      have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (μ xstar) (s := Iio (μ xstar)) fun y hy => ne_of_lt (mem_Iio.1 hy))
      have hle : γ w * rateD Fam w (μ xstar) (μ w) ≤ 0 := by
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin ⟨hy.1.le, hy.2.le⟩))
          (by linarith [hy.2])
      nlinarith
  refine ⟨hint, ?_⟩
  have hloc : IsLocalMin (uF Fam μ xstar γ w) v :=
    hmin.isLocalMin (Icc_mem_nhds hint.1 hint.2)
  exact hloc.hasDerivAt_eq_zero (hF v hv)

lemma u9_G_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) : 0 ≤ uG Fam μ xstar γ w := by
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin]
  obtain ⟨-, -, -, -, -, -, hnn, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  unfold uF
  exact add_nonneg (mul_nonneg h1 (hnn v0).1) (mul_nonneg h2 (hnn v0).2)

lemma u9_inf_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) :
    (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (uG Fam μ xstar γ w) := by
  obtain ⟨hfin, -, -, -, -, -, hnn, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  have hval : ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (uF Fam μ xstar γ w v) := by
    intro v hv
    rw [u9_rateE_eq Fam xstar v _ (hFam _ _) (hfin v hv).1,
      u9_rateE_eq Fam w v _ (hFam _ _) (hfin v hv).2,
      ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
      ← ENNReal.ofReal_add (mul_nonneg h1 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))
        (mul_nonneg h2 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))]
    rfl
  obtain ⟨v0, hv0, hmin⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  apply le_antisymm
  · rw [u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v0 hv0 hmin, ← hval v0 hv0]
    exact iInf₂_le _ hv0
  · refine le_iInf₂ fun v hv => ?_
    rw [hval v hv]
    exact ENNReal.ofReal_le_ofReal (u9_G_le Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ v hv)

/-- The value of the `[0,∞]`-valued objective on the segment. -/
lemma u12_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (w : Fin M) (hw : w ≠ xstar) (γ : Fin M → ℝ)
    (h1 : 0 ≤ γ xstar) (h2 : 0 ≤ γ w) (v : ℝ) (hv : v ∈ Icc (μ w) (μ xstar)) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
      ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (uF Fam μ xstar γ w v) := by
  obtain ⟨hfin, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  rw [u9_rateE_eq Fam xstar v _ (hFam _ _) (hfin v hv).1,
    u9_rateE_eq Fam w v _ (hFam _ _) (hfin v hv).2,
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))
      (mul_nonneg h2 (EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))))]
  rfl

/-- Under strict monotonicity of `D`, minimisers of `F(γ, ·)` depend continuously on `γ` at `α`. -/
lemma u12_root_loc {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M) (hw : w ≠ xstar) (α : Fin M → ℝ) (ha1 : 0 < α xstar) (ha2 : 0 < α w)
    (V : ℝ) (hV : V ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar α w) (Icc (μ w) (μ xstar)) V) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ γ in 𝓝 α, 0 < γ xstar ∧ 0 < γ w ∧ ∀ V' ∈ Icc (μ w) (μ xstar),
      IsMinOn (uF Fam μ xstar γ w) (Icc (μ w) (μ xstar)) V' → |V' - V| < η := by
  have hμΘ : ∀ x, μ x ∈ Θ x := fun x => (hΘ.1 x).2.2.1 ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hlt := hxstar w hw
  have hd1 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ xstar) ∈ effDom Fam xstar :=
    fun v hv => hΘ.2.2 xstar w _ (hμΘ xstar) _ (hμΘ w) _ (by rw [Set.uIcc_of_ge hlt.le]; exact hv)
  have hd2 : ∀ v ∈ Icc (μ w) (μ xstar), (v, μ w) ∈ effDom Fam w :=
    fun v hv => hΘ.2.2 w xstar _ (hμΘ w) _ (hμΘ xstar) _ (by rw [Set.uIcc_of_le hlt.le]; exact hv)
  have hφ : ∀ γ : Fin M → ℝ, 0 < γ xstar → 0 < γ w → ∀ u ∈ Icc (μ w) (μ xstar),
      ∀ v ∈ Icc (μ w) (μ xstar), u < v →
      γ xstar * rateD Fam xstar u (μ xstar) + γ w * rateD Fam w u (μ w) <
        γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w) := by
    intro γ g1 g2 u hu v hv huv
    have e1 := hS xstar (μ xstar) (hμΘ xstar) u v (hd1 u hu) (hd1 v hv) huv
    have e2 := hS w (μ w) (hμΘ w) u v (hd2 u hu) (hd2 v hv) huv
    have := mul_lt_mul_of_pos_left e1 g1
    have := mul_lt_mul_of_pos_left e2 g2
    linarith
  obtain ⟨hint, hfoc⟩ := u9_min_interior Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw α ha1 ha2 V hV hmin
  set e := min η (min (V - μ w) (μ xstar - V)) / 2 with he
  have hm : 0 < min η (min (V - μ w) (μ xstar - V)) :=
    lt_min hη (lt_min (by linarith [hint.1]) (by linarith [hint.2]))
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : e < η := by
    have := min_le_left η (min (V - μ w) (μ xstar - V)); rw [he]; linarith
  have he2 : e < V - μ w := by
    have := (min_le_right η (min (V - μ w) (μ xstar - V))).trans (min_le_left _ _); rw [he]; linarith
  have he3 : e < μ xstar - V := by
    have := (min_le_right η (min (V - μ w) (μ xstar - V))).trans (min_le_right _ _); rw [he]; linarith
  have hlo : V - e ∈ Icc (μ w) (μ xstar) := ⟨by linarith, by linarith⟩
  have hhi : V + e ∈ Icc (μ w) (μ xstar) := ⟨by linarith, by linarith⟩
  have hneg := hφ α ha1 ha2 _ hlo _ hV (by linarith)
  have hpos := hφ α ha1 ha2 _ hV _ hhi (by linarith)
  rw [hfoc] at hneg hpos
  have hc : ∀ v : ℝ, Continuous fun γ : Fin M → ℝ =>
      γ xstar * rateD Fam xstar v (μ xstar) + γ w * rateD Fam w v (μ w) := fun v =>
    ((continuous_apply xstar).mul continuous_const).add ((continuous_apply w).mul continuous_const)
  have t1 : ∀ᶠ γ in 𝓝 α, γ xstar * rateD Fam xstar (V - e) (μ xstar) +
      γ w * rateD Fam w (V - e) (μ w) < 0 := (hc (V - e)).continuousAt.eventually (gt_mem_nhds hneg)
  have t2 : ∀ᶠ γ in 𝓝 α, 0 < γ xstar * rateD Fam xstar (V + e) (μ xstar) +
      γ w * rateD Fam w (V + e) (μ w) := (hc (V + e)).continuousAt.eventually (lt_mem_nhds hpos)
  have t3 : ∀ᶠ γ in 𝓝 α, 0 < γ xstar :=
    (continuous_apply xstar).continuousAt.eventually (lt_mem_nhds ha1)
  have t4 : ∀ᶠ γ in 𝓝 α, 0 < γ w := (continuous_apply w).continuousAt.eventually (lt_mem_nhds ha2)
  filter_upwards [t1, t2, t3, t4] with γ g1 g2 g3 g4
  refine ⟨g3, g4, fun V' hV' hmin' => ?_⟩
  obtain ⟨-, hfoc'⟩ := u9_min_interior Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ g3 g4 V' hV' hmin'
  rw [abs_lt]
  constructor
  · by_contra hcon
    push_neg at hcon
    rcases eq_or_lt_of_le (show V' ≤ V - e by linarith) with h | h
    · rw [h] at hfoc'; linarith
    · have := hφ γ g3 g4 _ hV' _ hlo h; linarith
  · by_contra hcon
    push_neg at hcon
    rcases eq_or_lt_of_le (show V + e ≤ V' by linarith) with h | h
    · rw [← h] at hfoc'; linarith
    · have := hφ γ g3 g4 _ hhi _ hV' h; linarith

/-- Danskin-type derivative of the pairwise rate (4) at a positive allocation. -/
lemma u12_fderiv {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M) (hw : w ≠ xstar) (α : Fin M → ℝ) (ha1 : 0 < α xstar) (ha2 : 0 < α w)
    (V : ℝ) (hV : V ∈ Icc (μ w) (μ xstar))
    (hmin : IsMinOn (uF Fam μ xstar α w) (Icc (μ w) (μ xstar)) V) :
    HasFDerivAt (fun γ => uG Fam μ xstar γ w)
      (uR Fam μ xstar V • ContinuousLinearMap.proj xstar + uR Fam μ w V • ContinuousLinearMap.proj w :
        (Fin M → ℝ) →L[ℝ] ℝ) α := by
  obtain ⟨-, -, -, hder, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc1 := (hder V hV).1.continuousAt
  have hc2 := (hder V hV).2.continuousAt
  rw [Metric.continuousAt_iff] at hc1 hc2
  obtain ⟨η1, hη1, k1⟩ := hc1 (c / 2) (by linarith)
  obtain ⟨η2, hη2, k2⟩ := hc2 (c / 2) (by linarith)
  filter_upwards [u12_root_loc Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH hS w hw α ha1 ha2 V hV hmin (min η1 η2) (lt_min hη1 hη2)]
    with γ ⟨g1, g2, hloc⟩
  obtain ⟨V', hV', hmin'⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ
  have hd := hloc V' hV' hmin'
  have d1 : |uR Fam μ xstar V' - uR Fam μ xstar V| < c / 2 := by
    have := k1 (x := V') (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have d2 : |uR Fam μ w V' - uR Fam μ w V| < c / 2 := by
    have := k2 (x := V') (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_right _ _))
    rwa [Real.dist_eq] at this
  have eG : uG Fam μ xstar γ w = uF Fam μ xstar γ w V' := u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ V' hV' hmin'
  have eA : uG Fam μ xstar α w = uF Fam μ xstar α w V := u9_G_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw α V hV hmin
  have l1 := u9_G_le Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw γ V hV
  have l2 := u9_G_le Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH w hw α V' hV'
  have n1 : |γ xstar - α xstar| ≤ ‖γ - α‖ := by
    have := norm_le_pi_norm (γ - α) xstar; rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have n2 : |γ w - α w| ≤ ‖γ - α‖ := by
    have := norm_le_pi_norm (γ - α) w; rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs]
  unfold uF at eG eA l1 l2
  set p := γ xstar - α xstar
  set q := γ w - α w
  have m1 : |p * (uR Fam μ xstar V' - uR Fam μ xstar V)| ≤ ‖γ - α‖ * (c / 2) := by
    rw [abs_mul]; exact mul_le_mul n1 d1.le (abs_nonneg _) (norm_nonneg _)
  have m2 : |q * (uR Fam μ w V' - uR Fam μ w V)| ≤ ‖γ - α‖ * (c / 2) := by
    rw [abs_mul]; exact mul_le_mul n2 d2.le (abs_nonneg _) (norm_nonneg _)
  rw [abs_le] at m1 m2 ⊢
  have hp : γ xstar = α xstar + p := by simp [p]
  have hq : γ w = α w + q := by simp [q]
  rw [hp, hq] at eG l1
  constructor
  · nlinarith
  · nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (hne : ∃ x, x ≠ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ γ : Fin M → ℝ, (∀ x, 0 ≤ γ x) → ∑ x, γ x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∃ u : Fin M → ℝ, (∀ x, x ≠ xstar → u x ∈ Icc (μ x) (μ xstar)) ∧
      (∀ x, x ≠ xstar → ∀ v ∈ Icc (μ x) (μ xstar),
        ENNReal.ofReal (α xstar) * rateE Fam xstar (u x) (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x (u x) (μ x) ≤
        ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) ∧
      ∑ x ∈ univ.erase xstar, rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = 1 := by
  have hex : ∀ x, ∃ v : ℝ, x ≠ xstar →
      v ∈ Icc (μ x) (μ xstar) ∧ IsMinOn (uF Fam μ xstar α x) (Icc (μ x) (μ xstar)) v := by
    intro x
    by_cases hx : x = xstar
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨v, hv, hm⟩ := u9_exists_min Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α
      exact ⟨v, fun _ => ⟨hv, hm⟩⟩
  choose u hu using hex
  set G : (Fin M → ℝ) → Fin M → ℝ := fun γ w => uG Fam μ xstar γ w with hG
  set P : Fin M → ℝ := fun x => uR Fam μ xstar (u x) with hP
  set Q : Fin M → ℝ := fun x => uR Fam μ x (u x) with hQdef
  have hint : ∀ x, x ≠ xstar → u x ∈ Ioo (μ x) (μ xstar) := fun x hx =>
    (u9_min_interior Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α (hα _) (hα _) _ (hu x hx).1 (hu x hx).2).1
  have hQ : ∀ x, x ≠ xstar → 0 < Q x := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hRpos⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx
    exact hRpos _ (hu x hx).1 (ne_of_gt (hint x hx).1)
  have hPn : ∀ x, 0 ≤ P x := fun x => EReal.toReal_nonneg (rateI_nonneg Fam _ _ _ (hFam _ _))
  have hD : ∀ x, x ≠ xstar → HasFDerivAt (fun γ => G γ x)
      (P x • ContinuousLinearMap.proj xstar + Q x • ContinuousLinearMap.proj x :
        (Fin M → ℝ) →L[ℝ] ℝ) α := fun x hx =>
    u12_fderiv Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH hS x hx α (hα _) (hα _) _ (hu x hx).1 (hu x hx).2
  have hreal : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G γ y ≤ G α x := by
    intro γ hγ hγ1
    obtain ⟨x0, hx0⟩ := hne
    have hSn : (Finset.univ.erase xstar).Nonempty := ⟨x0, Finset.mem_erase.2 ⟨hx0, mem_univ _⟩⟩
    obtain ⟨xm, hxm, hxmin⟩ := Finset.exists_min_image _ (fun x => G α x) hSn
    have hxm' := Finset.ne_of_mem_erase hxm
    obtain ⟨y, hy, hle⟩ := hopt γ (fun x => (hγ x).le) hγ1 xm hxm'
    rw [u9_inf_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH y hy γ (hγ _).le (hγ _).le,
      u9_inf_eq Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH xm hxm' α (hα _).le (hα _).le,
      ENNReal.ofReal_le_ofReal_iff (u9_G_nonneg Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH xm hxm' α (hα _).le (hα _).le)] at hle
    refine ⟨y, hy, fun x hx => le_trans hle ?_⟩
    exact hxmin x (Finset.mem_erase.2 ⟨hx, mem_univ _⟩)
  have hsum := optimal_total_balance_of_hasFDerivAt G xstar α hα hα1 P Q hQ hD hreal
  refine ⟨u, fun x hx => (hu x hx).1, fun x hx v hv => ?_, ?_⟩
  · rw [u12_val Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α (hα _).le (hα _).le _ (hu x hx).1,
      u12_val Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx α (hα _).le (hα _).le v hv]
    exact ENNReal.ofReal_le_ofReal ((hu x hx).2 hv)
  · have hterm : ∀ x ∈ univ.erase xstar,
        rateE Fam xstar (u x) (μ xstar) / rateE Fam x (u x) (μ x) = ENNReal.ofReal (P x / Q x) := by
      intro x hx
      have hx' := ne_of_mem_erase hx
      obtain ⟨hfin, -⟩ := u9_basic Fam hFam μ Θ a b hΘ hA1 hA2 xstar hxstar hH x hx'
      rw [u9_rateE_eq Fam xstar _ _ (hFam _ _) (hfin _ (hu x hx').1).1,
        u9_rateE_eq Fam x _ _ (hFam _ _) (hfin _ (hu x hx').1).2,
        ENNReal.ofReal_div_of_pos (hQ x hx')]
      rfl
    rw [sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hPn x) (hQ x (ne_of_mem_erase hx)).le), hsum, ENNReal.ofReal_one]


