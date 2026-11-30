-- Prove2me | solution 1 for EthierKurtz.twoType_timeChanged_diffusion_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:33:57.255968+00:00
-- url     : https://prove2.me/submissions/1a757290-1b14-4ed0-9232-98bbf7c9c263

import Mathlib
import Definitions.hex_6e.hex_4c.Def_EthierKurtz_feedbackClock
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ContDiff

namespace K2d


-- ===== K2d_A.lean

noncomputable def ig (x₀ : ℝ) (β : ℝ≥0 → ℝ) (v : ℝ) : ℝ := (x₀ + β v.toNNReal)⁻¹

noncomputable def Iv (x₀ : ℝ) (β : ℝ≥0 → ℝ) (x : ℝ) : ℝ := ∫ v in (0:ℝ)..x, ig x₀ β v

def Sset (x₀ : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ≥0) : Set ℝ≥0 :=
  {u | (∀ v ≤ u, 0 < x₀ + β v) ∧ Iv x₀ β u ≤ (t : ℝ)}

noncomputable def sig (x₀ : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 := sSup (Sset x₀ β t)

open Classical in
lemma clock_eq (x₀ : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ≥0) :
    EthierKurtz.feedbackClock x₀ β t =
      if (∀ s, BddAbove (Sset x₀ β s)) then sig x₀ β t else 0 := rfl

section path

variable {x₀ : ℝ} {β : ℝ≥0 → ℝ}

lemma Sset_down {t : ℝ≥0} {u u' : ℝ≥0} (hβ : Continuous β) (hu : u ∈ Sset x₀ β t)
    (h : u' ≤ u) : u' ∈ Sset x₀ β t := by
  refine ⟨fun v hv => hu.1 v (hv.trans h), le_trans ?_ hu.2⟩
  have hcont : ContinuousOn (ig x₀ β) (Icc 0 (u : ℝ)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx' : x.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hx.2
    exact ((continuous_const.add (hβ.comp continuous_real_toNNReal)).continuousAt).inv₀
      (ne_of_gt (hu.1 _ hx'))
  have h1 : IntervalIntegrable (ig x₀ β) volume 0 (u' : ℝ) :=
    (hcont.mono (Icc_subset_Icc le_rfl (by exact_mod_cast h))).intervalIntegrable_of_Icc
      (NNReal.coe_nonneg _)
  have h2 : IntervalIntegrable (ig x₀ β) volume (u' : ℝ) (u : ℝ) :=
    (hcont.mono (Icc_subset_Icc (NNReal.coe_nonneg _) le_rfl)).intervalIntegrable_of_Icc
      (by exact_mod_cast h)
  unfold Iv
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have : 0 ≤ ∫ v in (u' : ℝ)..(u : ℝ), ig x₀ β v := by
    apply intervalIntegral.integral_nonneg (by exact_mod_cast h)
    intro x hx
    have hx' : x.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hx.2
    exact (inv_pos.2 (hu.1 _ hx')).le
  linarith

lemma Sset_mono {t t' : ℝ≥0} (h : t ≤ t') : Sset x₀ β t ⊆ Sset x₀ β t' :=
  fun _ hu => ⟨hu.1, hu.2.trans (by exact_mod_cast h)⟩

lemma zero_mem_Sset (hg0 : 0 < x₀ + β 0) (t : ℝ≥0) : (0 : ℝ≥0) ∈ Sset x₀ β t := by
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [nonpos_iff_eq_zero.1 hv]; exact hg0
  · simp [Iv]

lemma Sset_empty (hg0 : ¬ 0 < x₀ + β 0) (t : ℝ≥0) : Sset x₀ β t = ∅ := by
  ext u; simp only [mem_empty_iff_false, iff_false]
  intro hu; exact hg0 (hu.1 0 bot_le)

lemma sig_of_not (hg0 : ¬ 0 < x₀ + β 0) (t : ℝ≥0) : sig x₀ β t = 0 := by
  rw [sig, Sset_empty hg0, csSup_empty]; rfl

lemma ig_contAt (hβ : Continuous β) {x : ℝ} (h : 0 < x₀ + β x.toNNReal) :
    ContinuousAt (ig x₀ β) x :=
  ((continuous_const.add (hβ.comp continuous_real_toNNReal)).continuousAt).inv₀ (ne_of_gt h)

lemma ig_contOn (hβ : Continuous β) {u : ℝ≥0} (hpos : ∀ v ≤ u, 0 < x₀ + β v) :
    ContinuousOn (ig x₀ β) (Icc 0 (u : ℝ)) := by
  intro x hx
  exact (ig_contAt hβ (hpos _ (Real.toNNReal_le_iff_le_coe.2 hx.2))).continuousWithinAt

lemma ig_ii (hβ : Continuous β) {u : ℝ≥0} (hpos : ∀ v ≤ u, 0 < x₀ + β v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u) : IntervalIntegrable (ig x₀ β) volume a b :=
  ((ig_contOn hβ hpos).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

lemma Iv_sub (hβ : Continuous β) {u : ℝ≥0} (hpos : ∀ v ≤ u, 0 < x₀ + β v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    Iv x₀ β b - Iv x₀ β a = ∫ v in a..b, ig x₀ β v := by
  unfold Iv
  rw [← intervalIntegral.integral_add_adjacent_intervals (ig_ii hβ hpos le_rfl ha
    (hab.trans hb)) (ig_ii hβ hpos ha hab hb)]
  ring

lemma pos_below (hb : ∀ s, BddAbove (Sset x₀ β s)) {t : ℝ≥0} (hS : (Sset x₀ β t).Nonempty)
    {v : ℝ≥0} (hv : v < sig x₀ β t) : 0 < x₀ + β v := by
  obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hS hv
  exact hw.1 v hvw.le

lemma sig_mono (hb : ∀ s, BddAbove (Sset x₀ β s)) {t t' : ℝ≥0} (h : t ≤ t') :
    sig x₀ β t ≤ sig x₀ β t' := by
  rcases (Sset x₀ β t).eq_empty_or_nonempty with he | hne
  · rw [sig, he, csSup_empty]; exact bot_le
  · exact csSup_le_csSup (hb t') hne (Sset_mono h)

lemma ub (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s)) {t t' : ℝ≥0} (htt : t ≤ t')
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ v : ℝ≥0, sig x₀ β t ≤ v → v ≤ sig x₀ β t' → x₀ + β v ≤ L) :
    (sig x₀ β t' : ℝ) ≤ sig x₀ β t + L * (t' - t) := by
  have htt' : (0:ℝ) ≤ (t' : ℝ) - t := sub_nonneg.2 (by exact_mod_cast htt)
  rw [sig, NNReal.coe_sSup]
  refine Real.sSup_le ?_ (by have := NNReal.coe_nonneg (sig x₀ β t); positivity)
  rintro _ ⟨u, hu, rfl⟩
  by_contra hcon
  push Not at hcon
  set u' : ℝ := (u : ℝ) - L * (t' - t) with hu'def
  have hu'pos : (sig x₀ β t : ℝ) < u' := by rw [hu'def]; linarith
  have hu'0 : 0 ≤ u' := le_trans (NNReal.coe_nonneg _) hu'pos.le
  have hLt : 0 ≤ L * (t' - t) := mul_nonneg hL0.le htt'
  have hu'u : u' ≤ u := by rw [hu'def]; linarith
  have huσ : u ≤ sig x₀ β t' := le_csSup (hb t') hu
  have hmem : u'.toNNReal ∈ Sset x₀ β t := by
    refine ⟨fun v hv => hu.1 v (hv.trans (Real.toNNReal_le_iff_le_coe.2 hu'u)), ?_⟩
    rw [Real.coe_toNNReal _ hu'0]
    have hsub := Iv_sub hβ hu.1 hu'0 hu'u le_rfl
    have hint : ∫ v in u'..(u : ℝ), (fun _ => L⁻¹) v ≤ ∫ v in u'..(u : ℝ), ig x₀ β v := by
      apply intervalIntegral.integral_mono_on hu'u intervalIntegrable_const
        (ig_ii hβ hu.1 hu'0 hu'u le_rfl)
      intro x hx
      have hx0 : 0 ≤ x := hu'0.trans hx.1
      have h1 : sig x₀ β t ≤ x.toNNReal :=
        (Real.le_toNNReal_iff_coe_le hx0).2 (hu'pos.le.trans hx.1)
      have h2 : x.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hx.2
      exact inv_anti₀ (hu.1 _ h2) (hL _ h1 (h2.trans huσ))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have : ((u : ℝ) - u') * L⁻¹ = t' - t := by
      rw [hu'def]; field_simp; ring
    have h3 := hu.2
    linarith
  have := le_csSup (hb t) hmem
  have : (u'.toNNReal : ℝ) ≤ sig x₀ β t := by exact_mod_cast this
  rw [Real.coe_toNNReal _ hu'0] at this
  linarith

lemma Iv_sig_le (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s)) {t : ℝ≥0}
    (hS : (Sset x₀ β t).Nonempty) (hpos : 0 < x₀ + β (sig x₀ β t)) :
    Iv x₀ β (sig x₀ β t) ≤ t := by
  have hposall : ∀ v ≤ sig x₀ β t, 0 < x₀ + β v := by
    intro v hv
    rcases hv.lt_or_eq with h | h
    · exact pos_below hb hS h
    · rw [h]; exact hpos
  rcases (NNReal.coe_nonneg (sig x₀ β t)).lt_or_eq with hσ | hσ
  · have hcont : ContinuousOn (Iv x₀ β) (Icc 0 (sig x₀ β t : ℝ)) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
        (b := (sig x₀ β t : ℝ)) (f := ig x₀ β)
        (by rw [uIcc_of_le hσ.le]; exact (ig_contOn hβ hposall).integrableOn_Icc)
      rwa [uIcc_of_le hσ.le] at this
    have hw : ContinuousWithinAt (Iv x₀ β) (Iio (sig x₀ β t : ℝ)) (sig x₀ β t : ℝ) :=
      (hcont _ ⟨hσ.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hσ)
    refine le_of_tendsto hw.tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT hσ] with x hx
    have hxσ : x.toNNReal < sig x₀ β t := by
      rw [Real.toNNReal_lt_iff_lt_coe hx.1.le]; exact hx.2
    obtain ⟨w, hw, hxw⟩ := exists_lt_of_lt_csSup hS hxσ
    have := (Sset_down hβ hw hxw.le).2
    rwa [Real.coe_toNNReal _ hx.1.le] at this
  · rw [← hσ]; simp [Iv]

lemma lb (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s)) (hg0 : 0 < x₀ + β 0)
    {t t' : ℝ≥0} (htt : t ≤ t') {m : ℝ} (hm : 0 < m)
    (hgm : ∀ v : ℝ≥0, sig x₀ β t ≤ v → (v : ℝ) ≤ sig x₀ β t + m * (t' - t) → m ≤ x₀ + β v) :
    (sig x₀ β t : ℝ) + m * (t' - t) ≤ sig x₀ β t' := by
  have hS : (Sset x₀ β t).Nonempty := ⟨0, zero_mem_Sset hg0 t⟩
  have htt' : (0:ℝ) ≤ (t' : ℝ) - t := sub_nonneg.2 (by exact_mod_cast htt)
  set σ : ℝ := (sig x₀ β t : ℝ) with hσdef
  set u : ℝ := σ + m * (t' - t) with hudef
  have hσ0 : 0 ≤ σ := NNReal.coe_nonneg _
  have hσu : σ ≤ u := by rw [hudef]; nlinarith
  have hu0 : 0 ≤ u := hσ0.trans hσu
  have hposU : ∀ v ≤ u.toNNReal, 0 < x₀ + β v := by
    intro v hv
    by_cases h : sig x₀ β t ≤ v
    · have hv' : (v : ℝ) ≤ u := (Real.le_toNNReal_iff_coe_le hu0).1 hv
      exact lt_of_lt_of_le hm (hgm v h hv')
    · exact pos_below hb hS (lt_of_not_ge h)
  have hpσ : 0 < x₀ + β (sig x₀ β t) := lt_of_lt_of_le hm (hgm _ le_rfl hσu)
  have hIσ := Iv_sig_le hβ hb hS hpσ
  have hmem : u.toNNReal ∈ Sset x₀ β t' := by
    refine ⟨hposU, ?_⟩
    rw [Real.coe_toNNReal _ hu0]
    have hsub := Iv_sub hβ hposU hσ0 hσu (by rw [Real.coe_toNNReal _ hu0])
    have hint : ∫ v in σ..u, ig x₀ β v ≤ ∫ v in σ..u, (fun _ => m⁻¹) v := by
      apply intervalIntegral.integral_mono_on hσu
        (ig_ii hβ hposU hσ0 hσu (by rw [Real.coe_toNNReal _ hu0])) intervalIntegrable_const
      intro x hx
      have hx0 : 0 ≤ x := hσ0.trans hx.1
      have h1 : sig x₀ β t ≤ x.toNNReal := (Real.le_toNNReal_iff_coe_le hx0).2 hx.1
      have h2 : (x.toNNReal : ℝ) ≤ σ + m * (t' - t) := by
        rw [Real.coe_toNNReal _ hx0]; exact hx.2
      exact inv_anti₀ hm (hgm _ h1 h2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have : (u - σ) * m⁻¹ = t' - t := by rw [hudef]; field_simp; ring
    linarith
  have := le_csSup (hb t') hmem
  have : (u.toNNReal : ℝ) ≤ sig x₀ β t' := by exact_mod_cast this
  rwa [Real.coe_toNNReal _ hu0] at this

lemma sig_nonneg_g (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s))
    (hg0 : 0 ≤ x₀ + β 0) (t : ℝ≥0) : 0 ≤ x₀ + β (sig x₀ β t) := by
  by_cases hg : 0 < x₀ + β 0
  · have hS : (Sset x₀ β t).Nonempty := ⟨0, zero_mem_Sset hg t⟩
    rcases (NNReal.coe_nonneg (sig x₀ β t)).lt_or_eq with hσ | hσ
    · have hc : Continuous (fun r : ℝ => x₀ + β r.toNNReal) :=
        continuous_const.add (hβ.comp continuous_real_toNNReal)
      have hlim := (hc.tendsto (sig x₀ β t : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (sig x₀ β t : ℝ)))
      simp only [Real.toNNReal_coe] at hlim
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hσ] with x hx
      have hxσ : x.toNNReal < sig x₀ β t := by
        rw [Real.toNNReal_lt_iff_lt_coe hx.1.le]; exact hx.2
      exact (pos_below hb hS hxσ).le
    · have : sig x₀ β t = 0 := by exact_mod_cast hσ.symm
      rw [this]; exact hg0
  · rw [sig_of_not hg]; exact hg0

lemma sig_cont (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s))
    (hg0 : 0 < x₀ + β 0) : Continuous (sig x₀ β) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨L0, hL0⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := sig x₀ β (t + 1))).exists_bound_of_continuousOn
    ((continuous_const.add hβ).continuousOn (s := Icc 0 (sig x₀ β (t + 1))) (f := fun v => x₀ + β v))
  set L := max L0 0 + 1 with hLdef
  have hLpos : 0 < L := by positivity
  have hbound : ∀ v : ℝ≥0, v ≤ sig x₀ β (t + 1) → x₀ + β v ≤ L := by
    intro v hv
    have := hL0 v ⟨bot_le, hv⟩
    rw [Real.norm_eq_abs] at this
    have := le_abs_self (x₀ + β v)
    have := le_max_left L0 0
    linarith
  refine continuousAt_of_locally_lipschitz (r := 1) one_pos L ?_
  intro y hy
  rw [NNReal.dist_eq] at hy ⊢
  rw [NNReal.dist_eq]
  have hy1 : y ≤ t + 1 := by
    have := (abs_lt.1 hy).2
    have : (y : ℝ) ≤ t + 1 := by linarith
    exact_mod_cast this
  rcases le_total y t with h | h
  · have := ub hβ hb h hLpos (fun v _ hv => hbound v (hv.trans (sig_mono hb (by
      exact le_trans le_rfl (le_add_of_nonneg_right zero_le_one)))))
    have hm : (sig x₀ β y : ℝ) ≤ sig x₀ β t := by exact_mod_cast sig_mono hb h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by
      have : (y : ℝ) ≤ t := by exact_mod_cast h
      linarith)]
    linarith
  · have := ub hβ hb h hLpos (fun v _ hv => hbound v (hv.trans (sig_mono hb hy1)))
    have hm : (sig x₀ β t : ℝ) ≤ sig x₀ β y := by exact_mod_cast sig_mono hb h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by
      have : (t : ℝ) ≤ y := by exact_mod_cast h
      linarith)]
    linarith

lemma sig_deriv (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s))
    (hg0 : 0 < x₀ + β 0) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ => (sig x₀ β y.toNNReal : ℝ))
      (x₀ + β (sig x₀ β x.toNNReal)) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set c := x₀ + β (sig x₀ β x.toNNReal) with hcdef
  have hc0 : 0 ≤ c := sig_nonneg_g hβ hb hg0.le _
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1
    ((show Continuous (fun v : ℝ≥0 => x₀ + β v) from continuous_const.add hβ).continuousAt
      (x := sig x₀ β x.toNNReal)) ε hε
  have hσc : ContinuousAt (fun y : ℝ => sig x₀ β y.toNNReal) x :=
    ((sig_cont hβ hb hg0).comp continuous_real_toNNReal).continuousAt
  have hev := Metric.continuousAt_iff.1 hσc δ hδ
  obtain ⟨η, hη, hησ⟩ := hev
  have hpos' : 0 < c + ε + 1 := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show x < x + min η (δ / (c + ε + 1)) by
    have : 0 < min η (δ / (c + ε + 1)) := lt_min hη (div_pos hδ hpos')
    linarith)] with y hy
  have hxy : x < y := hy.1
  have hy0 : 0 ≤ y := hx.trans hxy.le
  have htt : x.toNNReal ≤ y.toNNReal := Real.toNNReal_le_toNNReal hxy.le
  have hdiff : ((y.toNNReal : ℝ) - x.toNNReal) = y - x := by
    rw [Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hx]
  have hyx1 : y - x < η := by have := min_le_left η (δ / (c + ε + 1)); linarith [hy.2]
  have hyx2 : y - x < δ / (c + ε + 1) := by
    have := min_le_right η (δ / (c + ε + 1)); linarith [hy.2]
  have hdist : dist (sig x₀ β y.toNNReal) (sig x₀ β x.toNNReal) < δ := by
    apply hησ; rw [Real.dist_eq, abs_of_pos (by linarith)]; exact hyx1
  rw [NNReal.dist_eq] at hdist
  have hmono : (sig x₀ β x.toNNReal : ℝ) ≤ sig x₀ β y.toNNReal := by
    exact_mod_cast sig_mono hb htt
  -- upper bound
  have hup := ub hβ hb htt (L := c + ε) (by linarith) (by
    intro v hv1 hv2
    have hv1' : (sig x₀ β x.toNNReal : ℝ) ≤ v := by exact_mod_cast hv1
    have hv2' : (v : ℝ) ≤ sig x₀ β y.toNNReal := by exact_mod_cast hv2
    have : dist v (sig x₀ β x.toNNReal) < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
      rw [abs_of_nonneg (by linarith)] at hdist; linarith
    have := hδg this
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    linarith)
  rw [hdiff] at hup
  -- lower bound
  have hlow : (sig x₀ β x.toNNReal : ℝ) + (c - ε) * (y - x) ≤ sig x₀ β y.toNNReal := by
    by_cases hm : 0 < c - ε
    · have := lb hβ hb hg0 htt hm (by
        intro v hv1 hv2
        have hv1' : (sig x₀ β x.toNNReal : ℝ) ≤ v := by exact_mod_cast hv1
        rw [hdiff] at hv2
        have hsmall : (c - ε) * (y - x) < δ := by
          have h1 : (c - ε) * (y - x) ≤ (c + ε + 1) * (y - x) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have h2 : (c + ε + 1) * (y - x) < δ := by
            rw [lt_div_iff₀ hpos'] at hyx2; linarith
          linarith
        have : dist v (sig x₀ β x.toNNReal) < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have := hδg this
        rw [Real.dist_eq] at this
        have := (abs_lt.1 this).1
        linarith)
      rwa [hdiff] at this
    · push Not at hm
      have : (c - ε) * (y - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (by linarith)
      linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < y - x), smul_eq_mul,
    abs_le]
  constructor <;> nlinarith

lemma sig_zero (hβ : Continuous β) : sig x₀ β 0 = 0 := by
  apply le_antisymm _ bot_le
  apply csSup_le'
  intro u hu
  by_contra hcon
  push Not at hcon
  have hu0 : (0:ℝ) < u := by exact_mod_cast hcon
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (ig_ii hβ hu.1 le_rfl hu0.le le_rfl)
    (fun x hx => inv_pos.2 (hu.1 _ (Real.toNNReal_le_iff_le_coe.2 hx.2.le))) hu0
  have h2 := hu.2
  simp only [NNReal.coe_zero] at h2
  unfold Iv at h2
  linarith

lemma tauK_eq (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s)) (t K : ℝ≥0) :
    sSup (Sset x₀ β t ∩ Icc 0 K) = min (sig x₀ β t) K := by
  rcases (Sset x₀ β t).eq_empty_or_nonempty with he | hne
  · rw [sig, he, empty_inter, csSup_empty]; simp
  rcases le_or_gt (sig x₀ β t) K with h | h
  · rw [min_eq_left h]
    have : Sset x₀ β t ∩ Icc 0 K = Sset x₀ β t := by
      apply inter_eq_left.2
      intro u hu; exact ⟨bot_le, (le_csSup (hb t) hu).trans h⟩
    rw [this]; rfl
  · rw [min_eq_right h.le]
    obtain ⟨w, hw, hKw⟩ := exists_lt_of_lt_csSup hne h
    have hK : K ∈ Sset x₀ β t := Sset_down hβ hw hKw.le
    exact IsGreatest.csSup_eq ⟨⟨hK, bot_le, le_rfl⟩, fun x hx => hx.2.2⟩

lemma junk_iff (hβ : Continuous β) :
    (¬ ∀ s, BddAbove (Sset x₀ β s)) ↔ ∃ n : ℕ, ∀ k : ℕ, (k : ℝ≥0) ∈ Sset x₀ β n := by
  constructor
  · intro h
    push Not at h
    obtain ⟨s, hs⟩ := h
    refine ⟨⌈s⌉₊, fun k => ?_⟩
    rw [not_bddAbove_iff] at hs
    obtain ⟨u, hu, hku⟩ := hs k
    exact Sset_mono (Nat.le_ceil s) (Sset_down hβ hu hku.le)
  · rintro ⟨n, hn⟩ h
    obtain ⟨B, hB⟩ := h n
    have := hB (hn (⌈B⌉₊ + 1))
    have h2 : B < ((⌈B⌉₊ + 1 : ℕ) : ℝ≥0) := by
      push_cast
      exact lt_of_le_of_lt (Nat.le_ceil B) (lt_add_one _)
    exact absurd this (not_le.2 h2)

end path

lemma sSup_lt_iff_rat {S : Set ℝ≥0} (hd : ∀ u ∈ S, ∀ u' ≤ u, u' ∈ S) (hbd : BddAbove S)
    {q : ℝ≥0} (hq : 0 < q) :
    sSup S < q ↔ ∃ d : ℚ, 0 ≤ d ∧ (d : ℝ) < q ∧ (d : ℝ).toNNReal ∉ S := by
  constructor
  · intro h
    obtain ⟨d, h1, h2⟩ := exists_rat_btwn (show ((sSup S : ℝ≥0) : ℝ) < q by exact_mod_cast h)
    have hd0 : (0:ℝ) ≤ d := (NNReal.coe_nonneg _).trans h1.le
    refine ⟨d, by exact_mod_cast hd0, h2, fun hm => ?_⟩
    have := le_csSup hbd hm
    have : ((d : ℝ).toNNReal : ℝ) ≤ sSup S := by exact_mod_cast this
    rw [Real.coe_toNNReal _ hd0] at this
    linarith
  · rintro ⟨d, hd0, hdq, hdS⟩
    have hd0' : (0:ℝ) ≤ d := by exact_mod_cast hd0
    have hup : sSup S ≤ (d : ℝ).toNNReal := by
      apply csSup_le'
      intro u hu
      by_contra hcon
      push Not at hcon
      exact hdS (hd u hu _ hcon.le)
    refine lt_of_le_of_lt hup ?_
    rw [Real.toNNReal_lt_iff_lt_coe hd0']; exact hdq


-- ===== K2d_B.lean

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def e (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℝ)

/-- second derivative -/
noncomputable def D2 (f : E2 → ℝ) : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f)

noncomputable def Lf (a : Fin 2 → Fin 2 → ℝ) (f : E2 → ℝ) (x : E2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, a i j * D2 f x (e i) (e j)

lemma fderiv_fderiv_apply {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E2) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = D2 f x v w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero x
  rw [fderiv_clm_apply h1 (differentiableAt_const w)]
  simp [D2]

lemma diffOp_eq (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E2) :
    EthierKurtz.diffusionMatrixOperator (fun x i j => x 0 * a i j) (fun _ => 0) f x =
      x 0 * Lf a f x := by
  unfold EthierKurtz.diffusionMatrixOperator Lf
  simp only [map_zero, add_zero, fderiv_fderiv_apply hf, e]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma vec_eq (δ : E2) : δ = ∑ i : Fin 2, δ i • e i := by
  ext k
  simp [e, Fin.sum_univ_two]
  fin_cases k <;> simp

lemma fderiv_coord (L : E2 →L[ℝ] ℝ) (δ : E2) : L δ = ∑ i : Fin 2, δ i * L (e i) := by
  conv_lhs => rw [vec_eq δ]
  simp [map_sum, map_smul]

lemma D2_coord (L : E2 →L[ℝ] E2 →L[ℝ] ℝ) (δ : E2) :
    L δ δ = ∑ i : Fin 2, ∑ j : Fin 2, δ i * δ j * L (e i) (e j) := by
  conv_lhs => rw [vec_eq δ]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma lip_of (g : E2 → (E2 →L[ℝ] E2 →L[ℝ] ℝ)) (hc : HasCompactSupport g) (h : ContDiff ℝ 1 g) :
    ∃ C, LipschitzWith C g := h.lipschitzWith_of_hasCompactSupport hc one_ne_zero

lemma taylor2 {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y δ : E2,
      |f (y + δ) - f y - fderiv ℝ f y δ - (1 / 2) * D2 f y δ δ| ≤ C * ‖δ‖ ^ 3 := by
  have hD2c : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1) le_rfl
  have hD2s : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) :=
    (hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  obtain ⟨Lc, hL⟩ := lip_of _ hD2s hD2c
  refine ⟨Lc, Lc.2, fun y δ => ?_⟩
  have hdf : Differentiable ℝ f :=
    (hf.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 1 f).differentiable one_ne_zero
  have hdf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => y + τ • δ) δ τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const δ).const_add y
  set Q : ℝ → ℝ := fun τ => fderiv ℝ f (y + τ • δ) δ - fderiv ℝ f y δ - τ * D2 f y δ δ with hQ
  set R : ℝ → ℝ := fun τ => f (y + τ • δ) - f y - τ * fderiv ℝ f y δ -
    τ ^ 2 / 2 * D2 f y δ δ with hR
  have hQd : ∀ τ, HasDerivAt Q (D2 f (y + τ • δ) δ δ - D2 f y δ δ) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => fderiv ℝ f (y + τ • δ)) (D2 f (y + τ • δ) δ) τ :=
      (hdf' (y + τ • δ)).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    have h2 := h1.clm_apply (hasDerivAt_const τ δ)
    have h3 := (h2.sub_const (fderiv ℝ f y δ)).sub ((hasDerivAt_id τ).mul_const (D2 f y δ δ))
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
    · simp
    · simp [hQ]
  have hRd : ∀ τ, HasDerivAt R (Q τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => f (y + τ • δ)) (fderiv ℝ f (y + τ • δ) δ) τ :=
      (hdf (y + τ • δ)).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    have h2 := ((h1.sub_const (f y)).sub ((hasDerivAt_id τ).mul_const (fderiv ℝ f y δ))).sub
      (((hasDerivAt_pow 2 τ).div_const 2).mul_const (D2 f y δ δ))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
    · simp [hQ]
    · simp [hR]
  have hQb : ∀ τ ∈ Icc (0:ℝ) 1, ‖Q τ‖ ≤ Lc * ‖δ‖ ^ 3 := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := Q) (a := 0) (b := 1)
      (C := Lc * ‖δ‖ ^ 3) (fun x _ => (hQd x).hasDerivWithinAt) (by
        intro x hx
        have h1 : ‖D2 f (y + x • δ) - D2 f y‖ ≤ Lc * ‖x • δ‖ := by
          have := hL.dist_le_mul (y + x • δ) y
          rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
        have h2 : ‖(D2 f (y + x • δ) - D2 f y) δ δ‖ ≤ ‖D2 f (y + x • δ) - D2 f y‖ * ‖δ‖ * ‖δ‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
        have hx1 : ‖x • δ‖ ≤ ‖δ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le
        simp only [ContinuousLinearMap.sub_apply] at h2
        calc ‖D2 f (y + x • δ) δ δ - D2 f y δ δ‖ ≤ ‖D2 f (y + x • δ) - D2 f y‖ * ‖δ‖ * ‖δ‖ := h2
          _ ≤ (Lc * ‖δ‖) * ‖δ‖ * ‖δ‖ := by
              gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hx1 Lc.2)
          _ = Lc * ‖δ‖ ^ 3 := by ring)
    intro τ hτ
    have h := this τ hτ
    have hQ0 : Q 0 = 0 := by simp [hQ]
    rw [hQ0, sub_zero] at h
    calc ‖Q τ‖ ≤ Lc * ‖δ‖ ^ 3 * (τ - 0) := h
      _ ≤ Lc * ‖δ‖ ^ 3 * 1 := by
          apply mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)
      _ = _ := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := R) (a := 0) (b := 1)
    (C := Lc * ‖δ‖ ^ 3) (fun x _ => (hRd x).hasDerivWithinAt)
    (fun x hx => hQb x (Ico_subset_Icc_self hx)) 1 ⟨zero_le_one, le_rfl⟩
  have hR0 : R 0 = 0 := by simp [hR]
  rw [hR0, sub_zero, Real.norm_eq_abs] at this
  simp only [hR, one_smul, one_mul, one_pow] at this
  simpa only [sub_zero, mul_one] using this


-- ===== K2d_D.lean

section mart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def past (X : Fin 2 → ℝ≥0 → Ω → ℝ) (q : ℝ≥0) : Ω → (Fin 2 × Set.Iic q → ℝ) :=
  fun w p => X p.1 p.2 w

def Fq (X : Fin 2 → ℝ≥0 → Ω → ℝ) (q : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (past X q) inferInstance

def incr (X : Fin 2 → ℝ≥0 → Ω → ℝ) (q h : ℝ≥0) : Ω → (Fin 2 → ℝ) :=
  fun w i => X i (q + h) w - X i q w

noncomputable def Yp (X : Fin 2 → ℝ≥0 → Ω → ℝ) (x₀ w₀ : ℝ) (u : ℝ≥0) (w : Ω) : E2 :=
  (x₀ + X 0 u w) • e 0 + (w₀ + X 1 u w) • e 1

structure GoodProc (P : Measure Ω) (X : Fin 2 → ℝ≥0 → Ω → ℝ) (a : Fin 2 → Fin 2 → ℝ) :
    Prop where
  meas : ∀ i u, Measurable (X i u)
  cont : ∀ i w, Continuous (fun u => X i u w)
  indep : ∀ q h, IndepFun (incr X q h) (past X q) P
  int1 : ∀ q h i, Integrable (fun w => incr X q h w i) P
  mean : ∀ q h i, ∫ w, incr X q h w i ∂P = 0
  int2 : ∀ q h i j, Integrable (fun w => incr X q h w i * incr X q h w j) P
  cov : ∀ q h i j, ∫ w, incr X q h w i * incr X q h w j ∂P = h * a i j
  int3 : ∀ q h i, Integrable (fun w => |incr X q h w i| ^ 3) P
  third : ∃ C, ∀ q h i, ∫ w, |incr X q h w i| ^ 3 ∂P ≤ C * (h * Real.sqrt h)
  symm : ∀ i j, a i j = a j i

variable {X : Fin 2 → ℝ≥0 → Ω → ℝ}

lemma past_meas (hm : ∀ i u, Measurable (X i u)) (q : ℝ≥0) : Measurable (past X q) :=
  measurable_pi_lambda _ fun p => hm p.1 p.2

lemma Fq_le (hm : ∀ i u, Measurable (X i u)) (q : ℝ≥0) : Fq X q ≤ mΩ :=
  (past_meas hm q).comap_le

lemma X_meas_Fq {q v : ℝ≥0} (hv : v ≤ q) (i : Fin 2) : Measurable[Fq X q] (X i v) := by
  have : X i v = (fun x : Fin 2 × Set.Iic q → ℝ => x (i, ⟨v, hv⟩)) ∘ past X q := rfl
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma Fq_mono {s q : ℝ≥0} (h : s ≤ q) : Fq X s ≤ Fq X q := by
  apply Measurable.comap_le
  exact @measurable_pi_lambda Ω _ _ (Fq X q) _ _ fun p => X_meas_Fq (p.2.2.trans h) p.1

lemma Yp_meas_Fq {q v : ℝ≥0} (hv : v ≤ q) (x₀ w₀ : ℝ) :
    Measurable[Fq X q] (Yp X x₀ w₀ v) := by
  unfold Yp
  exact ((measurable_const.add (X_meas_Fq hv 0)).smul_const _).add
    ((measurable_const.add (X_meas_Fq hv 1)).smul_const _)

lemma Yp_meas (hm : ∀ i u, Measurable (X i u)) (v : ℝ≥0) (x₀ w₀ : ℝ) :
    Measurable (Yp X x₀ w₀ v) :=
  (Yp_meas_Fq (X := X) (le_refl v) x₀ w₀).mono (Fq_le hm v) le_rfl

lemma Yp_cont (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ w₀ : ℝ) (w : Ω) :
    Continuous (fun u => Yp X x₀ w₀ u w) := by
  unfold Yp
  exact ((continuous_const.add (hc 0 w)).smul continuous_const).add
    ((continuous_const.add (hc 1 w)).smul continuous_const)

lemma Yp_coord0 (x₀ w₀ : ℝ) (u : ℝ≥0) (w : Ω) : Yp X x₀ w₀ u w 0 = x₀ + X 0 u w := by
  simp [Yp, e]

lemma Yp_add (x₀ w₀ : ℝ) (u h : ℝ≥0) (w : Ω) :
    Yp X x₀ w₀ (u + h) w = Yp X x₀ w₀ u w + (incr X u h w 0 • e 0 + incr X u h w 1 • e 1) := by
  simp only [Yp, incr, sub_smul, add_smul]
  abel

lemma indep_mul_int {P : Measure Ω} {m1 m2 : MeasurableSpace Ω} (hI : Indep m1 m2 P)
    {g k : Ω → ℝ} (hg : Measurable[m2] g) (hk : Measurable[m1] k) (hm1 : m1 ≤ mΩ)
    (hm2 : m2 ≤ mΩ) : ∫ w, g w * k w ∂P = (∫ w, g w ∂P) * ∫ w, k w ∂P := by
  have hI' : IndepFun g k P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hI hg.comap_le)
      hk.comap_le).symm
  exact hI'.integral_fun_mul_eq_mul_integral (hg.mono hm2 le_rfl).aestronglyMeasurable
    (hk.mono hm1 le_rfl).aestronglyMeasurable

lemma cube_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]

lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

lemma bdd_cont_cs {g : E2 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

lemma fderiv_e_cont {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (v : E2) :
    Continuous (fun x => fderiv ℝ f x v) :=
  ((hf.continuous_fderiv (by simp))).clm_apply continuous_const

lemma fderiv_e_cs {f : E2 → ℝ} (hfc : HasCompactSupport f) (v : E2) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hfc.fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [h])

lemma D2_e_cont {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E2) :
    Continuous (fun x => D2 f x v w) := by
  have : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1) le_rfl
  exact (this.continuous.clm_apply continuous_const).clm_apply continuous_const

lemma D2_e_cs {f : E2 → ℝ} (hfc : HasCompactSupport f) (v w : E2) :
    HasCompactSupport (fun x => D2 f x v w) :=
  ((hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [D2, h])

lemma Lf_cont {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin 2 → Fin 2 → ℝ) :
    Continuous (Lf a f) := by
  unfold Lf
  exact continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _
    fun j _ => continuous_const.mul (D2_e_cont hf _ _))

lemma Lf_cs {f : E2 → ℝ} (hfc : HasCompactSupport f) (a : Fin 2 → Fin 2 → ℝ) :
    HasCompactSupport (Lf a f) := by
  apply ((hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).mono
  intro x hx h
  apply hx
  simp [Lf, D2, h]

lemma int_bdd_mul {P : Measure Ω} {g k : Ω → ℝ} (hk : Integrable k P) (hg : Measurable g) {c : ℝ}
    (hc : ∀ w, |g w| ≤ c) : Integrable (fun w => g w * k w) P :=
  hk.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hc w)

lemma int_bdd {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ w, |g w| ≤ c) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable c (ae_of_all _ fun w => by simpa using hc w)

lemma iadd {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun w => f w + g w) P := hf.add hg

lemma isub {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun w => f w - g w) P := hf.sub hg

lemma one_step {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin 2 → Fin 2 → ℝ}
    (hG : GoodProc P X a) (x₀ w₀ : ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {s : ℝ≥0} {Z : Ω → ℝ} (hZm : Measurable[Fq X s] Z)
    {Cz : ℝ} (hCz : 0 ≤ Cz) (hZb : ∀ w, |Z w| ≤ Cz) :
    ∃ C', ∀ u h : ℝ≥0, s ≤ u →
      |(∫ w, Z w * (f (Yp X x₀ w₀ (u + h) w) - f (Yp X x₀ w₀ u w)) ∂P) -
        h * ∫ w, Z w * Lf a f (Yp X x₀ w₀ u w) ∂P| ≤ C' * (h * Real.sqrt h) := by
  obtain ⟨C, hC0, hC⟩ := taylor2 hf hfc
  obtain ⟨C3, hC3⟩ := hG.third
  obtain ⟨B0, -, hB0⟩ := bdd_cont_cs hf.continuous hfc
  choose B1 _ hB1 using fun i => bdd_cont_cs (fderiv_e_cont hf (e i)) (fderiv_e_cs hfc (e i))
  choose B2 _ hB2 using fun i j => bdd_cont_cs (D2_e_cont hf (e i) (e j)) (D2_e_cs hfc (e i) (e j))
  refine ⟨Cz * C * 4 * (2 * C3), fun u h hsu => ?_⟩
  set Y0 := fun w => Yp X x₀ w₀ u w with hY0
  set Y1 := fun w => Yp X x₀ w₀ (u + h) w with hY1
  set d := fun i w => incr X u h w i with hd
  set δv := fun w => d 0 w • e 0 + d 1 w • e 1 with hδv
  have hY1eq : ∀ w, Y1 w = Y0 w + δv w := fun w => Yp_add x₀ w₀ u h w
  have hZu : Measurable[Fq X u] Z := hZm.mono (Fq_mono hsu) le_rfl
  have hFle : Fq X u ≤ mΩ := Fq_le hG.meas u
  have hZa : Measurable Z := hZu.mono hFle le_rfl
  have hY0m : Measurable[Fq X u] Y0 := Yp_meas_Fq le_rfl x₀ w₀
  have hY1m : Measurable Y1 := Yp_meas hG.meas _ x₀ w₀
  set p1 := fun i w => fderiv ℝ f (Y0 w) (e i) with hp1
  set p2 := fun i j w => D2 f (Y0 w) (e i) (e j) with hp2
  have hp1m : ∀ i, Measurable[Fq X u] (fun w => Z w * p1 i w) := fun i =>
    hZu.mul ((fderiv_e_cont hf (e i)).measurable.comp hY0m)
  have hp2m : ∀ i j, Measurable[Fq X u] (fun w => Z w * p2 i j w) := fun i j =>
    hZu.mul ((D2_e_cont hf (e i) (e j)).measurable.comp hY0m)
  have hp1b : ∀ i w, |Z w * p1 i w| ≤ Cz * B1 i := fun i w => by
    rw [abs_mul]; exact mul_le_mul (hZb w) (hB1 i _) (abs_nonneg _) hCz
  have hp2b : ∀ i j w, |Z w * p2 i j w| ≤ Cz * B2 i j := fun i j w => by
    rw [abs_mul]; exact mul_le_mul (hZb w) (hB2 i j _) (abs_nonneg _) hCz
  -- independence
  have hI : Indep (MeasurableSpace.comap (incr X u h) inferInstance) (Fq X u) P :=
    (IndepFun_iff_Indep _ _ _).1 (hG.indep u h)
  have hcle : MeasurableSpace.comap (incr X u h) inferInstance ≤ mΩ :=
    (measurable_pi_lambda _ fun i => (hG.meas i _).sub (hG.meas i _)).comap_le
  have hdm : ∀ i, Measurable[MeasurableSpace.comap (incr X u h) inferInstance] (d i) :=
    fun i => (measurable_pi_apply i).comp (comap_measurable (incr X u h))
  have hE1 : ∀ i, ∫ w, (Z w * p1 i w) * d i w ∂P = 0 := fun i => by
    rw [indep_mul_int hI (hp1m i) (hdm i) hcle hFle]
    simp only [hd]; rw [hG.mean, mul_zero]
  have hE2 : ∀ i j, ∫ w, (Z w * p2 i j w) * (d i w * d j w) ∂P =
      (∫ w, Z w * p2 i j w ∂P) * (h * a i j) := fun i j => by
    rw [indep_mul_int (k := fun w => d i w * d j w) hI (hp2m i j) (by exact (hdm i).mul (hdm j))
      hcle hFle]
    simp only [hd]; rw [hG.cov]
  -- integrability
  have hiF1 : Integrable (fun w => Z w * (f (Y1 w) - f (Y0 w))) P := by
    refine int_bdd (hZa.mul ((hf.continuous.measurable.comp hY1m).sub
      (hf.continuous.measurable.comp (hY0m.mono hFle le_rfl)))) (c := Cz * (2 * B0)) fun w => ?_
    rw [abs_mul]
    refine mul_le_mul (hZb w) ?_ (abs_nonneg _) hCz
    have := abs_sub (f (Y1 w)) (f (Y0 w))
    linarith [hB0 (Y1 w), hB0 (Y0 w)]
  have hiA : ∀ i, Integrable (fun w => (Z w * p1 i w) * d i w) P := fun i =>
    int_bdd_mul (hG.int1 u h i) ((hp1m i).mono hFle le_rfl) (hp1b i)
  have hiB : ∀ i j, Integrable (fun w => (Z w * p2 i j w) * (d i w * d j w)) P := fun i j =>
    int_bdd_mul (hG.int2 u h i j) ((hp2m i j).mono hFle le_rfl) (hp2b i j)
  have hiC : ∀ i j, Integrable (fun w => Z w * p2 i j w) P := fun i j =>
    int_bdd ((hp2m i j).mono hFle le_rfl) (hp2b i j)
  set F2 := fun w => (Z w * p1 0 w) * d 0 w + (Z w * p1 1 w) * d 1 w with hF2
  set F3 := fun w => (Z w * p2 0 0 w) * (d 0 w * d 0 w) + (Z w * p2 0 1 w) * (d 0 w * d 1 w) +
    ((Z w * p2 1 0 w) * (d 1 w * d 0 w) + (Z w * p2 1 1 w) * (d 1 w * d 1 w)) with hF3
  have hiF2 : Integrable F2 P := iadd (hiA 0) (hiA 1)
  have hiF3 : Integrable F3 P := iadd (iadd (hiB 0 0) (hiB 0 1)) (iadd (hiB 1 0) (hiB 1 1))
  have hIF2 : ∫ w, F2 w ∂P = 0 := by
    simp only [hF2]; rw [integral_add (hiA 0) (hiA 1), hE1, hE1, add_zero]
  have hIF3 : ∫ w, F3 w ∂P = h * (∑ i : Fin 2, ∑ j : Fin 2, a i j * ∫ w, Z w * p2 i j w ∂P) := by
    simp only [hF3]
    rw [integral_add (iadd (hiB 0 0) (hiB 0 1)) (iadd (hiB 1 0) (hiB 1 1)),
      integral_add (hiB 0 0) (hiB 0 1), integral_add (hiB 1 0) (hiB 1 1), hE2, hE2, hE2, hE2]
    simp only [Fin.sum_univ_two]; ring
  have hLf : ∫ w, Z w * Lf a f (Y0 w) ∂P =
      (1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2, a i j * ∫ w, Z w * p2 i j w ∂P := by
    have : ∀ w, Z w * Lf a f (Y0 w) = (1 / 2) * (a 0 0 * (Z w * p2 0 0 w) +
        a 0 1 * (Z w * p2 0 1 w) + (a 1 0 * (Z w * p2 1 0 w) + a 1 1 * (Z w * p2 1 1 w))) := by
      intro w; simp only [Lf, hp2, Fin.sum_univ_two]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_add (iadd ((hiC 0 0).const_mul _) ((hiC 0 1).const_mul _))
      (iadd ((hiC 1 0).const_mul _) ((hiC 1 1).const_mul _)), integral_add ((hiC 0 0).const_mul _)
      ((hiC 0 1).const_mul _), integral_add ((hiC 1 0).const_mul _) ((hiC 1 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [Fin.sum_univ_two]
  -- pointwise remainder
  have hpt : ∀ w, |Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w| ≤
      Cz * C * 4 * (|d 0 w| ^ 3 + |d 1 w| ^ 3) := by
    intro w
    have hA : fderiv ℝ f (Y0 w) (δv w) = p1 0 w * d 0 w + p1 1 w * d 1 w := by
      simp only [hδv, hp1, map_add, map_smul, smul_eq_mul]; ring
    have hB : D2 f (Y0 w) (δv w) (δv w) = p2 0 0 w * (d 0 w * d 0 w) + p2 0 1 w * (d 0 w * d 1 w)
        + (p2 1 0 w * (d 1 w * d 0 w) + p2 1 1 w * (d 1 w * d 1 w)) := by
      simp only [hδv, hp2, map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have heq : Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w =
        Z w * (f (Y0 w + δv w) - f (Y0 w) - fderiv ℝ f (Y0 w) (δv w) -
          (1 / 2) * D2 f (Y0 w) (δv w) (δv w)) := by
      rw [hA, hB, ← hY1eq]; simp only [hF2, hF3]; ring
    rw [heq, abs_mul]
    have hn : ‖δv w‖ ≤ |d 0 w| + |d 1 w| := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, norm_e, mul_one, Real.norm_eq_abs, le_refl]
    have hn3 : ‖δv w‖ ^ 3 ≤ 4 * (|d 0 w| ^ 3 + |d 1 w| ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) hn 3).trans (cube_le _ _ (abs_nonneg _) (abs_nonneg _))
    calc |Z w| * |f (Y0 w + δv w) - f (Y0 w) - fderiv ℝ f (Y0 w) (δv w) -
          (1 / 2) * D2 f (Y0 w) (δv w) (δv w)| ≤ Cz * (C * ‖δv w‖ ^ 3) :=
          mul_le_mul (hZb w) (hC _ _) (abs_nonneg _) hCz
      _ ≤ Cz * (C * (4 * (|d 0 w| ^ 3 + |d 1 w| ^ 3))) := by gcongr
      _ = _ := by ring
  have hiR : Integrable (fun w => Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w) P :=
    isub (isub hiF1 hiF2) (hiF3.const_mul _)
  have hsplit : ∫ w, Z w * (f (Y1 w) - f (Y0 w)) ∂P = ∫ w, F2 w ∂P + (1 / 2) * ∫ w, F3 w ∂P +
      ∫ w, (Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w) ∂P := by
    rw [integral_sub (isub hiF1 hiF2) (hiF3.const_mul _), integral_sub hiF1 hiF2,
      integral_const_mul]; ring
  have hbound : |∫ w, (Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w) ∂P| ≤
      Cz * C * 4 * (2 * C3 * (h * Real.sqrt h)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hi3 : Integrable (fun w => Cz * C * 4 * (|d 0 w| ^ 3 + |d 1 w| ^ 3)) P :=
      (iadd (hG.int3 u h 0) (hG.int3 u h 1)).const_mul _
    refine (integral_mono hiR.abs hi3 hpt).trans ?_
    rw [integral_const_mul, integral_add (hG.int3 u h 0) (hG.int3 u h 1)]
    have h0 := hC3 u h 0
    have h1 := hC3 u h 1
    have hk : 0 ≤ Cz * C * 4 := by positivity
    calc Cz * C * 4 * ((∫ w, |d 0 w| ^ 3 ∂P) + ∫ w, |d 1 w| ^ 3 ∂P)
        ≤ Cz * C * 4 * (C3 * (h * Real.sqrt h) + C3 * (h * Real.sqrt h)) := by
          gcongr
      _ = _ := by ring
  rw [hsplit, hIF2, hIF3, hLf]
  have : (0 : ℝ) + 1 / 2 * (↑h * ∑ i : Fin 2, ∑ j : Fin 2, a i j * ∫ w, Z w * p2 i j w ∂P) +
      ∫ w, (Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w) ∂P -
      ↑h * (1 / 2 * ∑ i : Fin 2, ∑ j : Fin 2, a i j * ∫ w, Z w * p2 i j w ∂P) =
      ∫ w, (Z w * (f (Y1 w) - f (Y0 w)) - F2 w - (1 / 2) * F3 w) ∂P := by ring
  rw [this]
  calc _ ≤ _ := hbound
    _ = _ := by ring

lemma mart {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin 2 → Fin 2 → ℝ}
    (hG : GoodProc P X a) (x₀ w₀ : ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ}
    (hZm : Measurable[Fq X s] Z) {Cz : ℝ} (hCz : 0 ≤ Cz) (hZb : ∀ w, |Z w| ≤ Cz) :
    ∫ w, Z w * (f (Yp X x₀ w₀ t w) - f (Yp X x₀ w₀ s w) -
      ∫ v in (s : ℝ)..(t : ℝ), Lf a f (Yp X x₀ w₀ v.toNNReal w)) ∂P = 0 := by
  obtain ⟨C', hC'⟩ := one_step hG x₀ w₀ hf hfc hZm hCz hZb
  obtain ⟨B0, hB00, hB0⟩ := bdd_cont_cs hf.continuous hfc
  obtain ⟨BL, hBL0, hBL⟩ := bdd_cont_cs (Lf_cont hf a) (Lf_cs hfc a)
  have hZa : Measurable Z := hZm.mono (Fq_le hG.meas s) le_rfl
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  set Y := Yp X x₀ w₀ with hY
  have hYc : ∀ w, Continuous (fun x : ℝ => Y x.toNNReal w) := fun w =>
    (Yp_cont hG.cont x₀ w₀ w).comp continuous_real_toNNReal
  have hYm : ∀ x : ℝ, Measurable (Y x.toNNReal) := fun x => Yp_meas hG.meas _ _ _
  have hbf : ∀ x : ℝ, ∀ w, |Z w * f (Y x.toNNReal w)| ≤ Cz * B0 := fun x w => by
    rw [abs_mul]; exact mul_le_mul (hZb w) (hB0 _) (abs_nonneg _) hCz
  have hbL : ∀ x : ℝ, ∀ w, |Z w * Lf a f (Y x.toNNReal w)| ≤ Cz * BL := fun x w => by
    rw [abs_mul]; exact mul_le_mul (hZb w) (hBL _) (abs_nonneg _) hCz
  have hint_f : ∀ x : ℝ, Integrable (fun w => Z w * f (Y x.toNNReal w)) P := fun x =>
    int_bdd (hZa.mul (hf.continuous.measurable.comp (hYm x))) (hbf x)
  have hint_L : ∀ x : ℝ, Integrable (fun w => Z w * Lf a f (Y x.toNNReal w)) P := fun x =>
    int_bdd (hZa.mul ((Lf_cont hf a).measurable.comp (hYm x))) (hbL x)
  set φ := fun x : ℝ => ∫ w, Z w * f (Y x.toNNReal w) ∂P with hφ
  set ψ := fun x : ℝ => ∫ w, Z w * Lf a f (Y x.toNNReal w) ∂P with hψ
  have hφc : Continuous φ :=
    continuous_of_dominated (bound := fun _ => Cz * B0) (fun x => (hint_f x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hbf x w)
      (integrable_const _)
      (ae_of_all _ fun w => continuous_const.mul (hf.continuous.comp (hYc w)))
  have hψc : Continuous ψ :=
    continuous_of_dominated (bound := fun _ => Cz * BL) (fun x => (hint_L x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hbL x w)
      (integrable_const _)
      (ae_of_all _ fun w => continuous_const.mul ((Lf_cont hf a).comp (hYc w)))
  have hderiv : ∀ x ∈ Ioo (s : ℝ) t, HasDerivWithinAt φ (ψ x) (Ioi x) x := by
    intro x hx
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg s).trans hx.1.le
    have hsu : s ≤ x.toNNReal := (Real.le_toNNReal_iff_coe_le hx0).2 hx.1.le
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    set K := |C'| + 1 with hK
    have hKpos : 0 < K := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show x < x + (ε / K) ^ 2 by
      have : 0 < (ε / K) ^ 2 := by positivity
      linarith)] with y hy
    have hyx : 0 < y - x := by linarith [hy.1]
    have hkey := hC' x.toNNReal (y - x).toNNReal hsu
    have hsum : x.toNNReal + (y - x).toNNReal = y.toNNReal := by
      rw [← Real.toNNReal_add hx0 hyx.le]; congr 1; ring
    rw [hsum, Real.coe_toNNReal _ hyx.le] at hkey
    have hφdiff : φ y - φ x = ∫ w, Z w * (f (Y y.toNNReal w) - f (Y x.toNNReal w)) ∂P := by
      simp only [hφ]
      rw [← integral_sub (hint_f y) (hint_f x)]
      congr 1; ext w; ring
    have hs : Real.sqrt (y - x) ≤ ε / K := by
      calc Real.sqrt (y - x) ≤ Real.sqrt ((ε / K) ^ 2) := Real.sqrt_le_sqrt (by linarith [hy.2])
        _ = ε / K := Real.sqrt_sq (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hyx, smul_eq_mul, hφdiff]
    have hsq0 : 0 ≤ Real.sqrt (y - x) := Real.sqrt_nonneg _
    calc _ ≤ C' * ((y - x) * Real.sqrt (y - x)) := hkey
      _ ≤ K * ((y - x) * Real.sqrt (y - x)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hK]; linarith [le_abs_self C']
      _ ≤ K * ((y - x) * (ε / K)) := by gcongr
      _ = ε * (y - x) := by field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst' hφc.continuousOn
    hderiv (hψc.intervalIntegrable _ _)
  haveI : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) t)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  have hprod : Integrable (Function.uncurry fun (x : ℝ) w => Z w * Lf a f (Y x.toNNReal w))
      ((volume.restrict (uIoc (s : ℝ) t)).prod P) := by
    refine Integrable.of_bound ?_ (Cz * BL) (ae_of_all _ fun p => ?_)
    · exact (measurable_uncurry_of_continuous_of_measurable
        (fun w => continuous_const.mul ((Lf_cont hf a).comp (hYc w)))
        (fun x => hZa.mul ((Lf_cont hf a).measurable.comp (hYm x)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hbL p.1 p.2
  have hswap := intervalIntegral_integral_swap hprod
  have hIw : ∀ w, ∫ x in (s : ℝ)..t, Z w * Lf a f (Y x.toNNReal w) =
      Z w * ∫ v in (s : ℝ)..(t : ℝ), Lf a f (Y v.toNNReal w) := fun w =>
    intervalIntegral.integral_const_mul _ _
  have hint_I : Integrable (fun w => Z w * ∫ v in (s : ℝ)..(t : ℝ), Lf a f (Y v.toNNReal w)) P := by
    have := hprod.integral_prod_right
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hIw, intervalIntegral.integral_of_le hst', uIoc_of_le hst']
  have hint_ft : Integrable (fun w => Z w * f (Y t w)) P := by
    simpa using hint_f t
  have hint_fs : Integrable (fun w => Z w * f (Y s w)) P := by
    simpa using hint_f s
  have heq : ∀ w, Z w * (f (Y t w) - f (Y s w) - ∫ v in (s : ℝ)..(t : ℝ), Lf a f (Y v.toNNReal w))
      = Z w * f (Y t w) - Z w * f (Y s w) - Z w * ∫ v in (s : ℝ)..(t : ℝ), Lf a f (Y v.toNNReal w) :=
    fun w => by ring
  simp_rw [heq]
  rw [integral_sub (isub hint_ft hint_fs) hint_I, integral_sub hint_ft hint_fs]
  simp_rw [← hIw]
  rw [← hswap]
  have h1 : φ t = ∫ w, Z w * f (Y t w) ∂P := by simp [hφ]
  have h2 : φ s = ∫ w, Z w * f (Y s w) ∂P := by simp [hφ]
  rw [← h1, ← h2, ← hFTC]
  simp only [hψ]
  ring

end mart


-- ===== K2d_E1.lean

section measgen

variable {Ω : Type*} [MeasurableSpace Ω]

lemma meas_pint (H : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry H)) (q : ℝ) :
    Measurable (fun w => ∫ v in (0:ℝ)..q, H v w) := by
  have h1 : StronglyMeasurable (fun w => ∫ v, H v w ∂(volume.restrict (Ioc 0 q))) :=
    hm.stronglyMeasurable.integral_prod_left
  have h2 : StronglyMeasurable (fun w => ∫ v, H v w ∂(volume.restrict (Ioc q 0))) :=
    hm.stronglyMeasurable.integral_prod_left
  simp only [intervalIntegral]
  exact h1.measurable.sub h2.measurable

lemma meas_Iv (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ w, Continuous fun v => Z v w) (x₀ q : ℝ) :
    Measurable (fun w => Iv x₀ (fun v => Z v w) q) := by
  unfold Iv ig
  apply meas_pint (fun v w => (x₀ + Z v.toNNReal w)⁻¹)
  have : Measurable (Function.uncurry fun (v : ℝ) w => x₀ + Z v.toNNReal w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => continuous_const.add ((hZc w).comp continuous_real_toNNReal))
      (fun v => measurable_const.add (hZm _))
  exact this.inv

lemma dyadic_le (m : ℕ) (v : ℝ≥0) : ((⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ≥0)) / 2 ^ m ≤ v := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

lemma dyadic_tendsto (v : ℝ≥0) :
    Tendsto (fun m : ℕ => ((⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ≥0)) / 2 ^ m) atTop (𝓝 v) := by
  rw [← NNReal.tendsto_coe]
  have hlow : ∀ m : ℕ, (v : ℝ) - (1 / 2) ^ m ≤ ((((⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ≥0)) / 2 ^ m : ℝ≥0) : ℝ) := by
    intro m
    have h1 := Nat.lt_floor_add_one ((2:ℝ≥0) ^ m * v)
    have h1' : ((2:ℝ) ^ m * v) < (⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have : ((v : ℝ) - (1 / 2) ^ m) * 2 ^ m = 2 ^ m * v - 1 := by
      rw [sub_mul, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]; ring
    rw [this]; linarith
  have hup : ∀ m : ℕ, ((((⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ≥0)) / 2 ^ m : ℝ≥0) : ℝ) ≤ v := fun m => by
    exact_mod_cast dyadic_le m v
  have hlim : Tendsto (fun m : ℕ => (v : ℝ) - (1 / 2) ^ m) atTop (𝓝 v) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub (v : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

lemma meas_pos (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ w, Continuous fun v => Z v w) (x₀ : ℝ) (q : ℝ≥0) :
    MeasurableSet {w | ∀ v ≤ q, 0 < x₀ + Z v w} := by
  have hset : {w | ∀ v ≤ q, 0 < x₀ + Z v w} = ⋃ n : ℕ, ⋂ k : ℕ, ⋂ m : ℕ,
      {w | (k : ℝ≥0) / 2 ^ m ≤ q → 1 / ((n : ℝ) + 1) ≤ x₀ + Z ((k : ℝ≥0) / 2 ^ m) w} := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨v0, hv0, hmin⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := q)).exists_isMinOn
        ⟨0, bot_le, bot_le⟩ (f := fun v => x₀ + Z v w)
        ((continuous_const.add (hZc w)).continuousOn)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h v0 hv0.2)
      refine ⟨n, fun k m hkm => ?_⟩
      have := hmin (show (k : ℝ≥0) / 2 ^ m ∈ Icc 0 q from ⟨bot_le, hkm⟩)
      simp only [mem_setOf_eq] at this
      linarith
    · rintro ⟨n, hn⟩ v hv
      have hlim : Tendsto (fun m : ℕ => x₀ + Z (((⌊(2:ℝ≥0) ^ m * v⌋₊ : ℝ≥0)) / 2 ^ m) w) atTop
          (𝓝 (x₀ + Z v w)) :=
        ((continuous_const.add (hZc w)).tendsto v).comp (dyadic_tendsto v)
      have hge : 1 / ((n : ℝ) + 1) ≤ x₀ + Z v w := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun m => ?_)
        exact hn _ m ((dyadic_le m v).trans hv)
      have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hset]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => MeasurableSet.iInter fun m => ?_
  by_cases hp : (k : ℝ≥0) / 2 ^ m ≤ q
  · simp only [hp, true_implies]
    exact measurableSet_le measurable_const (measurable_const.add (hZm _))
  · simp only [hp, false_implies, setOf_true, MeasurableSet.univ]

lemma meas_mem (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ w, Continuous fun v => Z v w) (x₀ : ℝ) (u t : ℝ≥0) :
    MeasurableSet {w | u ∈ Sset x₀ (fun v => Z v w) t} :=
  (meas_pos Z hZm hZc x₀ u).inter (measurableSet_le (meas_Iv Z hZm hZc x₀ u) measurable_const)

end measgen

lemma Sset_congr {x₀ : ℝ} {β1 β2 : ℝ≥0 → ℝ} {u : ℝ≥0} (h : ∀ v ≤ u, β1 v = β2 v) (t : ℝ≥0) :
    u ∈ Sset x₀ β1 t ↔ u ∈ Sset x₀ β2 t := by
  have hI : Iv x₀ β1 u = Iv x₀ β2 u := by
    unfold Iv ig
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (NNReal.coe_nonneg u)] at hx
    simp only
    rw [h _ (Real.toNNReal_le_iff_le_coe.2 hx.2)]
  unfold Sset
  simp only [mem_setOf_eq, hI]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun v hv => (h v hv) ▸ h1 v hv, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun v hv => (h v hv).symm ▸ h1 v hv, h2⟩

section opt

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℝ≥0 → Ω → ℝ}

lemma memS_Fq (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) {u q : ℝ≥0} (huq : u ≤ q)
    (t : ℝ≥0) : MeasurableSet[Fq X q] {w | u ∈ Sset x₀ (fun v => X 0 v w) t} := by
  have := @meas_mem Ω (Fq X q) (fun v w => X 0 (min v q) w)
    (fun v => X_meas_Fq (min_le_right v q) 0)
    (fun w => (hc 0 w).comp (continuous_id.min continuous_const)) x₀ u t
  convert this using 1
  ext w
  simp only [mem_setOf_eq]
  exact Sset_congr (fun v hv => by rw [min_eq_left (hv.trans huq)]) t

noncomputable def tauK (x₀ : ℝ) (X : Fin 2 → ℝ≥0 → Ω → ℝ) (K t : ℝ≥0) (w : Ω) : ℝ≥0 :=
  sSup (Sset x₀ (fun v => X 0 v w) t ∩ Icc 0 K)

lemma tauK_le (x₀ : ℝ) (K t : ℝ≥0) (w : Ω) : tauK x₀ X K t w ≤ K :=
  csSup_le' fun _ hx => hx.2.2

lemma tauK_mono (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) (K : ℝ≥0) {r s : ℝ≥0}
    (h : r ≤ s) (w : Ω) : tauK x₀ X K r w ≤ tauK x₀ X K s w := by
  unfold tauK
  rcases (Sset x₀ (fun v => X 0 v w) r ∩ Icc 0 K).eq_empty_or_nonempty with he | hne
  · rw [he, csSup_empty]; exact bot_le
  · exact csSup_le_csSup ⟨K, fun _ hx => hx.2.2⟩ hne (inter_subset_inter_left _ (Sset_mono h))

lemma tauK_opt (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) (K t p : ℝ≥0) :
    MeasurableSet[Fq X p] {w | tauK x₀ X K t w < p} := by
  rcases eq_zero_or_pos p with hp | hp
  · subst hp; simp
  by_cases hpK : K < p
  · have : {w | tauK x₀ X K t w < p} = univ :=
      eq_univ_of_forall fun w => lt_of_le_of_lt (tauK_le x₀ K t w) hpK
    rw [this]; exact MeasurableSet.univ
  push Not at hpK
  have hset : {w | tauK x₀ X K t w < p} = ⋃ d : ℚ,
      {w | (0 ≤ d ∧ (d : ℝ) < p) ∧ (d : ℝ).toNNReal ∉ Sset x₀ (fun v => X 0 v w) t} := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, tauK]
    rw [sSup_lt_iff_rat (S := Sset x₀ (fun v => X 0 v w) t ∩ Icc 0 K)
      (fun u hu u' hu' => ⟨Sset_down (hc 0 w) hu.1 hu', bot_le, hu'.trans hu.2.2⟩)
      ⟨K, fun _ hx => hx.2.2⟩ hp]
    apply exists_congr; intro d
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, h1⟩, fun hm => h2 ⟨hm, bot_le, ?_⟩⟩
      exact (Real.toNNReal_le_iff_le_coe.2 (h1.le.trans (by exact_mod_cast hpK)))
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨h0, h1, fun hm => h2 hm.1⟩
  rw [hset]
  refine MeasurableSet.iUnion fun d => ?_
  by_cases hd : 0 ≤ d ∧ (d : ℝ) < p
  · simp only [hd, true_and]
    have hdp : (d : ℝ).toNNReal ≤ p := Real.toNNReal_le_iff_le_coe.2 hd.2.le
    exact (memS_Fq hc x₀ hdp t).compl
  · simp only [hd, false_and, setOf_false, MeasurableSet.empty]

lemma tauK_meas (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ : ℝ) (K t : ℝ≥0) : Measurable (tauK x₀ X K t) := by
  apply measurable_of_Iio
  intro p
  exact (Fq_le hm p) _ (tauK_opt hc x₀ K t p)

lemma min_tauK_meas (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) (K t q : ℝ≥0) :
    Measurable[Fq X q] (fun w => min (tauK x₀ X K t w) q) := by
  apply @measurable_of_Iio ℝ≥0 Ω _ _ _ (Fq X q)
  intro p
  by_cases hqp : q < p
  · have : (fun w => min (tauK x₀ X K t w) q) ⁻¹' Iio p = univ :=
      eq_univ_of_forall fun w => lt_of_le_of_lt (min_le_right _ _) hqp
    rw [this]; exact MeasurableSet.univ
  · push Not at hqp
    have : (fun w => min (tauK x₀ X K t w) q) ⁻¹' Iio p = {w | tauK x₀ X K t w < p} := by
      ext w; simp only [mem_preimage, mem_Iio, mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (not_lt.2 hqp)
      · intro h; exact Or.inl h
    rw [this]
    exact Fq_mono hqp _ (tauK_opt hc x₀ K t p)

lemma Yp_stop_meas (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ w₀ : ℝ) {q : ℝ≥0}
    (ρ : Ω → ℝ≥0) (hρ : Measurable[Fq X q] ρ) (hρq : ∀ w, ρ w ≤ q) :
    Measurable[Fq X q] (fun w => Yp X x₀ w₀ (ρ w) w) := by
  have hU := measurable_uncurry_of_continuous_of_measurable (m := Fq X q)
    (u := fun v w => Yp X x₀ w₀ (min v q) w)
    (fun w => (Yp_cont hc x₀ w₀ w).comp (continuous_id.min continuous_const))
    (fun v => Yp_meas_Fq (min_le_right v q) x₀ w₀)
  have := hU.comp (hρ.prodMk (@measurable_id Ω (Fq X q)))
  convert this using 1
  ext w : 1
  simp [Function.uncurry, min_eq_left (hρq w)]

end opt


-- ===== K2d_E2.lean

lemma sum_ite_lt (F : ℕ → ℝ) {j M : ℕ} (hjM : j ≤ M) :
    ∑ k ∈ Finset.range M, (if k < j then F k else 0) = ∑ k ∈ Finset.range j, F k := by
  induction M with
  | zero => rw [Nat.le_zero.1 hjM]; simp
  | succ M ih =>
    rcases hjM.lt_or_eq with h | h
    · rw [Finset.sum_range_succ, ih (Nat.lt_succ_iff.1 h), if_neg (not_lt.2 (Nat.lt_succ_iff.1 h)),
        add_zero]
    · subst h
      exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)

lemma tele (g : ℕ → ℝ) {i j M : ℕ} (hij : i ≤ j) (hjM : j ≤ M) :
    ∑ k ∈ Finset.range M, (if i ≤ k ∧ k < j then g (k + 1) - g k else 0) = g j - g i := by
  have h1 : ∀ k, (if i ≤ k ∧ k < j then g (k + 1) - g k else 0) =
      (if k < j then g (k + 1) - g k else 0) - (if k < i then g (k + 1) - g k else 0) := by
    intro k
    by_cases hk1 : k < i
    · rw [if_neg (by omega), if_pos (by omega), if_pos hk1, sub_self]
    · by_cases hk2 : k < j
      · rw [if_pos ⟨by omega, hk2⟩, if_pos hk2, if_neg hk1, sub_zero]
      · rw [if_neg (by omega), if_neg hk2, if_neg hk1, sub_zero]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, sum_ite_lt _ hjM, sum_ite_lt _ (hij.trans hjM),
    Finset.sum_range_sub, Finset.sum_range_sub]
  ring

lemma lt_grid_iff (τ : ℝ≥0) (n k : ℕ) :
    τ < (k : ℝ≥0) / 2 ^ n ↔ ⌊(2:ℝ≥0) ^ n * τ⌋₊ + 1 ≤ k := by
  rw [lt_div_iff₀ (by positivity), mul_comm, Nat.add_one_le_iff, Nat.floor_lt (by positivity)]

lemma grid_tendsto (τ : ℝ≥0) :
    Tendsto (fun n : ℕ => (((⌊(2:ℝ≥0) ^ n * τ⌋₊ + 1 : ℕ) : ℝ≥0)) / 2 ^ n) atTop (𝓝 τ) := by
  rw [← NNReal.tendsto_coe]
  have hlow : ∀ n : ℕ, (τ : ℝ) ≤ (((((⌊(2:ℝ≥0) ^ n * τ⌋₊ + 1 : ℕ) : ℝ≥0)) / 2 ^ n : ℝ≥0) : ℝ) := by
    intro n
    have := ((lt_grid_iff τ n _).2 le_rfl).le
    exact_mod_cast this
  have hup : ∀ n : ℕ, (((((⌊(2:ℝ≥0) ^ n * τ⌋₊ + 1 : ℕ) : ℝ≥0)) / 2 ^ n : ℝ≥0) : ℝ) ≤
      τ + (1 / 2) ^ n := by
    intro n
    have h1 := Nat.floor_le (show (0:ℝ≥0) ≤ 2 ^ n * τ by positivity)
    have h1' : (⌊(2:ℝ≥0) ^ n * τ⌋₊ : ℝ) ≤ 2 ^ n * τ := by exact_mod_cast h1
    push_cast
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_pow]
    linarith
  have hlim : Tendsto (fun n : ℕ => (τ : ℝ) + (1 / 2) ^ n) atTop (𝓝 τ) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).const_add (τ : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

section grid

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℝ≥0 → Ω → ℝ}

noncomputable def Gm (X : Fin 2 → ℝ≥0 → Ω → ℝ) (x₀ w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ)
    (f : E2 → ℝ) (u : ℝ≥0) (w : Ω) : ℝ :=
  f (Yp X x₀ w₀ u w) - ∫ v in (0:ℝ)..(u : ℝ), Lf a f (Yp X x₀ w₀ v.toNNReal w)

lemma Gm_cont (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ)
    {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (w : Ω) : Continuous (fun u => Gm X x₀ w₀ a f u w) := by
  unfold Gm
  have hL : Continuous (fun v : ℝ => Lf a f (Yp X x₀ w₀ v.toNNReal w)) :=
    (Lf_cont hf a).comp ((Yp_cont hc x₀ w₀ w).comp continuous_real_toNNReal)
  exact (hf.continuous.comp (Yp_cont hc x₀ w₀ w)).sub
    ((intervalIntegral.continuous_primitive (fun _ _ => hL.intervalIntegrable _ _) 0).comp
      NNReal.continuous_coe)

lemma Gm_meas (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ≥0) :
    Measurable (Gm X x₀ w₀ a f u) := by
  unfold Gm
  refine (hf.continuous.measurable.comp (Yp_meas hm u x₀ w₀)).sub ?_
  apply meas_pint (fun v w => Lf a f (Yp X x₀ w₀ v.toNNReal w))
  exact measurable_uncurry_of_continuous_of_measurable
    (fun w => (Lf_cont hf a).comp ((Yp_cont hc x₀ w₀ w).comp continuous_real_toNNReal))
    (fun v => (Lf_cont hf a).measurable.comp (Yp_meas hm _ x₀ w₀))

lemma Gm_bound (x₀ w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} {B0 BL : ℝ}
    (hB0 : ∀ x, |f x| ≤ B0) (hBL : ∀ x, |Lf a f x| ≤ BL) {T u : ℝ≥0} (hu : u ≤ T) (w : Ω) :
    |Gm X x₀ w₀ a f u w| ≤ B0 + BL * T := by
  unfold Gm
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (u : ℝ))
    (C := BL) (f := fun v => Lf a f (Yp X x₀ w₀ v.toNNReal w))
    (fun x _ => by rw [Real.norm_eq_abs]; exact hBL _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg u)] at h1
  have hBL0 : 0 ≤ BL := (abs_nonneg _).trans (hBL 0)
  have : BL * u ≤ BL * T := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hBL0
  calc _ ≤ |f (Yp X x₀ w₀ u w)| + |∫ v in (0:ℝ)..(u : ℝ), Lf a f (Yp X x₀ w₀ v.toNNReal w)| :=
        abs_sub _ _
    _ ≤ _ := by linarith [hB0 (Yp X x₀ w₀ u w)]

lemma Gm_diff (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ w₀ : ℝ)
    (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (p q : ℝ≥0) (w : Ω) :
    Gm X x₀ w₀ a f q w - Gm X x₀ w₀ a f p w = f (Yp X x₀ w₀ q w) - f (Yp X x₀ w₀ p w) -
      ∫ v in (p : ℝ)..(q : ℝ), Lf a f (Yp X x₀ w₀ v.toNNReal w) := by
  have hL : Continuous (fun v : ℝ => Lf a f (Yp X x₀ w₀ v.toNNReal w)) :=
    (Lf_cont hf a).comp ((Yp_cont hc x₀ w₀ w).comp continuous_real_toNNReal)
  unfold Gm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hL.intervalIntegrable 0 p)
    (hL.intervalIntegrable p q)]
  ring

lemma grid {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin 2 → Fin 2 → ℝ}
    (hG : GoodProc P X a) (x₀ w₀ : ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {K : ℝ≥0} (τ1 τ2 : Ω → ℝ≥0) (h12 : ∀ w, τ1 w ≤ τ2 w)
    (h2K : ∀ w, τ2 w ≤ K) (hτ2 : ∀ p, MeasurableSet[Fq X p] {w | τ2 w < p})
    (W : Ω → ℝ) {Cw : ℝ} (hCw : 0 ≤ Cw) (hWb : ∀ w, |W w| ≤ Cw)
    (hWF : ∀ p, Measurable[Fq X p] (fun w => if τ1 w < p then W w else 0)) :
    ∫ w, W w * (Gm X x₀ w₀ a f (τ2 w) w - Gm X x₀ w₀ a f (τ1 w) w) ∂P = 0 := by
  obtain ⟨B0, -, hB0⟩ := bdd_cont_cs hf.continuous hfc
  obtain ⟨BL, -, hBL⟩ := bdd_cont_cs (Lf_cont hf a) (Lf_cs hfc a)
  set G := Gm X x₀ w₀ a f with hGdef
  -- grid times
  set tk : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / 2 ^ n with htk
  set ι : ℕ → ℝ≥0 → ℕ := fun n τ => ⌊(2:ℝ≥0) ^ n * τ⌋₊ + 1 with hι
  set Mn : ℕ → ℕ := fun n => ⌊(2:ℝ≥0) ^ n * K⌋₊ + 1 with hMn
  set Zk : ℕ → ℕ → Ω → ℝ := fun n k w =>
    (if τ1 w < tk n k then W w else 0) * (if τ2 w < tk n k then 0 else 1) with hZk
  have hZkm : ∀ n k, Measurable[Fq X (tk n k)] (Zk n k) := fun n k =>
    (hWF (tk n k)).mul (Measurable.ite (hτ2 (tk n k)) measurable_const measurable_const)
  have hZkb : ∀ n k w, |Zk n k w| ≤ Cw := by
    intro n k w
    simp only [hZk]
    split_ifs <;> simp [hWb w, hCw]
  have hZk_eq : ∀ n k w, Zk n k w = if ι n (τ1 w) ≤ k ∧ k < ι n (τ2 w) then W w else 0 := by
    intro n k w
    simp only [hZk, hι, htk, lt_grid_iff]
    split_ifs <;> (try simp) <;> omega
  -- each grid increment has zero mean
  have hstep : ∀ n k, ∫ w, Zk n k w * (G (tk n (k + 1)) w - G (tk n k) w) ∂P = 0 := by
    intro n k
    have hle : tk n k ≤ tk n (k + 1) := by
      simp only [htk]; gcongr; exact_mod_cast Nat.le_succ k
    have := mart hG x₀ w₀ hf hfc hle (hZkm n k) hCw (hZkb n k)
    rw [← this]
    congr 1; ext w
    rw [Gm_diff hG.cont x₀ w₀ a hf]
  -- pointwise telescoping
  have hptw : ∀ n w, W w * (G (((ι n (τ2 w) : ℕ) : ℝ≥0) / 2 ^ n) w -
      G (((ι n (τ1 w) : ℕ) : ℝ≥0) / 2 ^ n) w) =
      ∑ k ∈ Finset.range (Mn n), Zk n k w * (G (tk n (k + 1)) w - G (tk n k) w) := by
    intro n w
    have h1 : ι n (τ1 w) ≤ ι n (τ2 w) := by
      simp only [hι]; exact Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (h12 w) (by positivity))) 1
    have h2 : ι n (τ2 w) ≤ Mn n := by
      simp only [hι, hMn]; exact Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (h2K w) (by positivity))) 1
    have := tele (fun k => G (tk n k) w) h1 h2
    simp only [htk] at this
    simp_rw [hZk_eq]
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [htk]
  have hFn : ∀ n, ∫ w, W w * (G (((ι n (τ2 w) : ℕ) : ℝ≥0) / 2 ^ n) w -
      G (((ι n (τ1 w) : ℕ) : ℝ≥0) / 2 ^ n) w) ∂P = 0 := by
    intro n
    simp_rw [hptw n]
    rw [integral_finset_sum]
    · exact Finset.sum_eq_zero fun k _ => hstep n k
    · intro k _
      refine int_bdd (c := Cw * (2 * (B0 + BL * (tk n (k + 1) + 0)))) ?_ fun w => ?_
      · exact ((hZkm n k).mono (Fq_le hG.meas _) le_rfl).mul
          ((Gm_meas hG.meas hG.cont x₀ w₀ a hf _).sub (Gm_meas hG.meas hG.cont x₀ w₀ a hf _))
      · rw [abs_mul]
        refine mul_le_mul (hZkb n k w) ?_ (abs_nonneg _) hCw
        have hle : tk n k ≤ tk n (k + 1) := by
          simp only [htk]; gcongr; exact_mod_cast Nat.le_succ k
        have e1 := Gm_bound (X := X) x₀ w₀ a hB0 hBL (le_refl (tk n (k + 1))) w
        have e2 := Gm_bound (X := X) x₀ w₀ a hB0 hBL hle w
        rw [add_zero]
        linarith [abs_sub (G (tk n (k + 1)) w) (G (tk n k) w)]
  -- dominated convergence
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n w => W w * (G (((ι n (τ2 w) : ℕ) : ℝ≥0) / 2 ^ n) w -
      G (((ι n (τ1 w) : ℕ) : ℝ≥0) / 2 ^ n) w))
    (f := fun w => W w * (G (τ2 w) w - G (τ1 w) w))
    (fun _ => Cw * (2 * (B0 + BL * (K + 1))))
    (fun n => by
      simp_rw [hptw n]
      exact (Finset.measurable_sum _ fun k _ =>
        ((hZkm n k).mono (Fq_le hG.meas _) le_rfl).mul
          ((Gm_meas hG.meas hG.cont x₀ w₀ a hf _).sub
            (Gm_meas hG.meas hG.cont x₀ w₀ a hf _))).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hWb w) ?_ (abs_nonneg _) hCw
      have hτle : ∀ τ : ℝ≥0, τ ≤ K → ((ι n τ : ℕ) : ℝ≥0) / 2 ^ n ≤ K + 1 := by
        intro τ hτ
        have h1 : (⌊(2:ℝ≥0) ^ n * τ⌋₊ : ℝ≥0) ≤ 2 ^ n * τ := Nat.floor_le (by positivity)
        simp only [hι]
        rw [div_le_iff₀ (by positivity)]
        push_cast
        have h2 : (1 : ℝ≥0) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        calc (⌊(2:ℝ≥0) ^ n * τ⌋₊ : ℝ≥0) + 1 ≤ 2 ^ n * τ + 2 ^ n := add_le_add h1 h2
          _ ≤ (K + 1) * 2 ^ n := by rw [add_mul, one_mul, mul_comm]; gcongr
      have e1 := Gm_bound (X := X) x₀ w₀ a hB0 hBL (hτle _ (h2K w)) w
      have e2 := Gm_bound (X := X) x₀ w₀ a hB0 hBL (hτle _ ((h12 w).trans (h2K w))) w
      push_cast at e1 e2
      linarith [abs_sub (G (((ι n (τ2 w) : ℕ) : ℝ≥0) / 2 ^ n) w)
        (G (((ι n (τ1 w) : ℕ) : ℝ≥0) / 2 ^ n) w)])
    (ae_of_all _ fun w => by
      refine Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
      · exact ((Gm_cont hG.cont x₀ w₀ a hf w).tendsto _).comp (grid_tendsto (τ2 w))
      · exact ((Gm_cont hG.cont x₀ w₀ a hf w).tendsto _).comp (grid_tendsto (τ1 w)))
  simp_rw [hFn] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end grid


-- ===== K2d_E3.lean

lemma amgm_int {g : ℝ → ℝ} {k N : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hgc : ContinuousOn g (Icc 0 k)) (hpos : ∀ v ∈ Icc 0 k, 0 < g v)
    (hI : ∫ v in (0:ℝ)..k, (g v)⁻¹ ≤ N) : k ^ 2 / N ≤ ∫ v in (0:ℝ)..k, g v := by
  set l := N / k with hl
  have hl0 : 0 < l := div_pos hN hk
  have hint1 : IntervalIntegrable g volume 0 k := hgc.intervalIntegrable_of_Icc hk.le
  have hint2 : IntervalIntegrable (fun v => (g v)⁻¹) volume 0 k :=
    (hgc.inv₀ (fun v hv => (hpos v hv).ne')).intervalIntegrable_of_Icc hk.le
  have hmono : ∫ v in (0:ℝ)..k, (fun _ => (2:ℝ)) v ≤
      ∫ v in (0:ℝ)..k, (l * g v + l⁻¹ * (g v)⁻¹) := by
    apply intervalIntegral.integral_mono_on hk.le intervalIntegrable_const
      ((hint1.const_mul l).add (hint2.const_mul l⁻¹))
    intro v hv
    have hg := hpos v hv
    have h0 : 0 < l * g v := mul_pos hl0 hg
    have key : 2 ≤ l * g v + (l * g v)⁻¹ := by
      rw [← sub_nonneg]
      have : l * g v + (l * g v)⁻¹ - 2 = (l * g v - 1) ^ 2 / (l * g v) := by
        field_simp; ring
      rw [this]; positivity
    rw [mul_inv] at key; simpa using key
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hint1.const_mul l) (hint2.const_mul l⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h1 : l⁻¹ * ∫ v in (0:ℝ)..k, (g v)⁻¹ ≤ l⁻¹ * N :=
    mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hl0.le)
  have hlN : l⁻¹ * N = k := by rw [hl]; field_simp
  have hA : k ≤ l * ∫ v in (0:ℝ)..k, g v := by linarith
  rw [div_le_iff₀ hN]
  have h2 := mul_le_mul_of_nonneg_right hA hk.le
  have h3 : l * (∫ v in (0:ℝ)..k, g v) * k = (∫ v in (0:ℝ)..k, g v) * N := by
    rw [hl]; field_simp
  nlinarith

section junk

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℝ≥0 → Ω → ℝ}

lemma X0_ae {P : Measure Ω} (hzero0 : ∀ᵐ w ∂P, X 0 0 w = 0) (u : ℝ≥0) :
    X 0 u =ᵐ[P] fun w => incr X 0 u w 0 := by
  filter_upwards [hzero0] with w hw
  simp [incr, hw]

lemma junk_null {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin 2 → Fin 2 → ℝ}
    (hG : GoodProc P X a) (hzero0 : ∀ᵐ w ∂P, X 0 0 w = 0) (x₀ : ℝ) :
    ∀ᵐ w ∂P, ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s) := by
  have ha0 : 0 ≤ a 0 0 := by
    have h := hG.cov 0 1 0 0
    simp only [NNReal.coe_one, one_mul] at h
    rw [← h]; exact integral_nonneg fun w => mul_self_nonneg _
  -- moments of |X0 u|
  have hX0int : ∀ u : ℝ≥0, Integrable (X 0 u) P := fun u =>
    (hG.int1 0 u 0).congr (X0_ae hzero0 u).symm
  have hX0sq : ∀ u : ℝ≥0, ∫ w, X 0 u w ^ 2 ∂P = u * a 0 0 := by
    intro u
    rw [← hG.cov 0 u 0 0]
    apply integral_congr_ae
    filter_upwards [X0_ae hzero0 u] with w hw
    rw [hw, sq]
  have hX0sqint : ∀ u : ℝ≥0, Integrable (fun w => X 0 u w ^ 2) P := by
    intro u
    refine (hG.int2 0 u 0 0).congr ?_
    filter_upwards [X0_ae hzero0 u] with w hw
    rw [hw, sq]
  have habs : ∀ (k : ℝ) (u : ℝ≥0), 0 < k → (u : ℝ) ≤ k →
      ∫ w, |X 0 u w| ∂P ≤ (1 + a 0 0) / 2 * Real.sqrt k := by
    intro k u hk huk
    set c := Real.sqrt k with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hk
    have hpt : ∀ w, |X 0 u w| ≤ c / 2 + X 0 u w ^ 2 / (2 * c) := by
      intro w
      have : 0 ≤ (|X 0 u w| - c) ^ 2 := sq_nonneg _
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (X 0 u w)]
    calc ∫ w, |X 0 u w| ∂P ≤ ∫ w, (c / 2 + X 0 u w ^ 2 / (2 * c)) ∂P :=
          integral_mono (hX0int u).abs ((integrable_const _).add ((hX0sqint u).div_const _)) hpt
      _ = c / 2 + (u * a 0 0) / (2 * c) := by
          rw [integral_add (integrable_const _) ((hX0sqint u).div_const _), integral_const,
            integral_div, hX0sq]
          simp
      _ ≤ c / 2 + (k * a 0 0) / (2 * c) := by
          gcongr
      _ = (1 + a 0 0) / 2 * c := by
          have : k = c * c := by rw [hc, Real.mul_self_sqrt hk.le]
          rw [this]; field_simp
  -- the main estimate for each level N
  have hJ : ∀ N : ℕ, P {w | ∀ k : ℕ, (k : ℝ≥0) ∈ Sset x₀ (fun v => X 0 v w) ((N : ℝ≥0) + 1)} = 0 := by
    intro N
    set J := {w | ∀ k : ℕ, (k : ℝ≥0) ∈ Sset x₀ (fun v => X 0 v w) ((N : ℝ≥0) + 1)} with hJdef
    set Nr : ℝ := (N : ℝ) + 1 with hNr
    have hNr0 : 0 < Nr := by positivity
    -- R_k
    have hFm : Measurable (Function.uncurry fun (v : ℝ) w => |X 0 v.toNNReal w|) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun w => ((hG.cont 0 w).comp continuous_real_toNNReal).abs)
        (fun v => (hG.meas 0 _).abs)
    have hbound : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, (∀ w ∈ J, ε ≤ ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w|) →
        ε * P.real J ≤ k * ((1 + a 0 0) / 2 * Real.sqrt k) := by
      intro k hk ε hε
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) k)) :=
        isFiniteMeasure_restrict.2 (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      have hprod : Integrable (Function.uncurry fun (v : ℝ) w => |X 0 v.toNNReal w|)
          ((volume.restrict (uIoc (0 : ℝ) k)).prod P) := by
        rw [integrable_prod_iff hFm.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun v => by simpa [Function.uncurry] using (hX0int v.toNNReal).abs, ?_⟩
        refine Integrable.of_bound ?_ ((1 + a 0 0) / 2 * Real.sqrt k) ?_
        · exact (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        · rw [ae_restrict_iff' measurableSet_uIoc]
          refine ae_of_all _ fun v hv => ?_
          rw [uIoc_of_le hk0.le] at hv
          simp only [Function.uncurry_apply_pair, norm_abs_eq_norm, Real.norm_eq_abs]
          rw [abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
          exact habs k _ hk0 (by rw [Real.coe_toNNReal _ hv.1.le]; exact hv.2)
      have hRint : Integrable (fun w => ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w|) P := by
        refine hprod.integral_prod_right.congr (ae_of_all _ fun w => ?_)
        simp only [Function.uncurry_apply_pair]
        rw [intervalIntegral.integral_of_le hk0.le, uIoc_of_le hk0.le]
      have hE : ∫ w, (∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w|) ∂P ≤
          k * ((1 + a 0 0) / 2 * Real.sqrt k) := by
        rw [← intervalIntegral_integral_swap hprod]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (k : ℝ))
          (C := (1 + a 0 0) / 2 * Real.sqrt k) (f := fun v => ∫ w, |X 0 v.toNNReal w| ∂P)
          (fun v hv => by
            rw [uIoc_of_le hk0.le] at hv
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
            exact habs k _ hk0 (by rw [Real.coe_toNNReal _ hv.1.le]; exact hv.2))
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hk0] at this
        linarith [le_abs_self (∫ v in (0:ℝ)..(k : ℝ), (∫ w, |X 0 v.toNNReal w| ∂P))]
      have hM := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun w => intervalIntegral.integral_nonneg hk0.le fun v _ => abs_nonneg _)
        hRint ε
      have hsub : P.real J ≤ P.real {w | ε ≤ ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w|} :=
        measureReal_mono (fun w hw => hε w hw)
      by_cases hε0 : 0 ≤ ε
      · calc ε * P.real J ≤ ε * P.real {w | ε ≤ ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w|} :=
              mul_le_mul_of_nonneg_left hsub hε0
          _ ≤ _ := hM.trans hE
      · push Not at hε0
        have : ε * P.real J ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0.le measureReal_nonneg
        have : 0 ≤ k * ((1 + a 0 0) / 2 * Real.sqrt k) := by positivity
        linarith
    -- lower bound for w ∈ J
    have hlow : ∀ k : ℕ, 0 < k → ∀ w ∈ J,
        (k : ℝ) ^ 2 / Nr - x₀ * k ≤ ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w| := by
      intro k hk w hw
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hm := hw k
      have hpos : ∀ v ∈ Icc (0:ℝ) k, 0 < x₀ + X 0 v.toNNReal w := fun v hv =>
        hm.1 _ (Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2))
      have hgc : Continuous (fun v : ℝ => x₀ + X 0 v.toNNReal w) :=
        continuous_const.add ((hG.cont 0 w).comp continuous_real_toNNReal)
      have hI : ∫ v in (0:ℝ)..(k : ℝ), (x₀ + X 0 v.toNNReal w)⁻¹ ≤ Nr := by
        have := hm.2
        simp only [Iv, ig, NNReal.coe_natCast] at this
        simpa [hNr] using this
      have ham := amgm_int hk0 hNr0 hgc.continuousOn hpos hI
      have hgc' : Continuous (fun v : ℝ => X 0 v.toNNReal w) :=
        (hG.cont 0 w).comp continuous_real_toNNReal
      rw [intervalIntegral.integral_add intervalIntegrable_const (hgc'.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at ham
      have h2 : ∫ v in (0:ℝ)..(k : ℝ), X 0 v.toNNReal w ≤
          ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w| :=
        intervalIntegral.integral_mono_on hk0.le (hgc'.intervalIntegrable _ _)
          (hgc'.abs.intervalIntegrable _ _)
          (fun v _ => le_abs_self _)
      linarith
    -- conclude
    have hreal : P.real J = 0 := by
      by_contra hne
      have hpos : 0 < P.real J := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      set δ := P.real J
      set A := (1 + a 0 0) * Nr / δ with hA
      obtain ⟨k, hk⟩ := exists_nat_gt (A ^ 2 + 2 * Nr * |x₀| + 1)
      have hk1 : 0 < k := by
        have : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
        exact_mod_cast this
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hε : ∀ w ∈ J, (k : ℝ) ^ 2 / (2 * Nr) ≤ ∫ v in (0:ℝ)..(k : ℝ), |X 0 v.toNNReal w| := by
        intro w hw
        have := hlow k hk1 w hw
        have hx : x₀ * k ≤ (k : ℝ) ^ 2 / (2 * Nr) := by
          rw [le_div_iff₀ (by positivity)]
          have : 2 * Nr * |x₀| ≤ k := by linarith [sq_nonneg A]
          nlinarith [mul_le_mul_of_nonneg_right this hk0.le,
            mul_nonneg (sub_nonneg.2 (le_abs_self x₀)) (by positivity : (0:ℝ) ≤ k * (2 * Nr))]
        have : (k : ℝ) ^ 2 / Nr = 2 * ((k : ℝ) ^ 2 / (2 * Nr)) := by field_simp
        linarith
      have hb := hbound k hk1 _ hε
      -- hb : k^2/(2Nr) * δ ≤ k * ((1+a)/2 * √k)
      have hsq : A < Real.sqrt k := by
        rw [Real.lt_sqrt (by positivity)]
        nlinarith [abs_nonneg x₀]
      have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
      have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
      -- from hb: δ * k ≤ (1+a) Nr √k  ⇒ δ √k ≤ (1+a) Nr ⇒ √k ≤ A
      have h1 : δ * (k : ℝ) ^ 2 ≤ (1 + a 0 0) * Nr * (k * Real.sqrt k) := by
        have := hb
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
        nlinarith
      have h2 : δ * Real.sqrt k ≤ (1 + a 0 0) * Nr := by
        have hkk : (k : ℝ) ^ 2 = k * (Real.sqrt k * Real.sqrt k) := by rw [hsk]; ring
        rw [hkk] at h1
        have h3 : (k * Real.sqrt k) * (δ * Real.sqrt k) ≤ (k * Real.sqrt k) * ((1 + a 0 0) * Nr) := by
          nlinarith
        exact le_of_mul_le_mul_left h3 (by positivity)
      have : Real.sqrt k ≤ A := by
        rw [hA, le_div_iff₀ hpos]; linarith
      linarith
    exact (measureReal_eq_zero_iff).1 hreal
  -- assemble
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hJ)
  intro w hw
  simp only [mem_setOf_eq] at hw
  obtain ⟨n, hn⟩ := (junk_iff (hG.cont 0 w)).1 hw
  simp only [mem_iUnion, mem_setOf_eq]
  refine ⟨n, fun k => Sset_mono ?_ (hn k)⟩
  exact le_add_of_nonneg_right zero_le_one

end junk


-- ===== K2d_E4.lean

section assembly

lemma sig_cont' {x₀ : ℝ} {β : ℝ≥0 → ℝ} (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s)) :
    Continuous (sig x₀ β) := by
  by_cases hg : 0 < x₀ + β 0
  · exact sig_cont hβ hb hg
  · have : sig x₀ β = fun _ => 0 := funext (sig_of_not hg)
    rw [this]; exact continuous_const

/-- change of variables along the clock -/
lemma clock_cov {x₀ : ℝ} {β : ℝ≥0 → ℝ} (hβ : Continuous β) (hb : ∀ s, BddAbove (Sset x₀ β s))
    (hβ0 : β 0 = 0) (hx₀ : 0 ≤ x₀) (g : ℝ≥0 → ℝ) (hg : Continuous g) {u : ℝ} (hu : 0 ≤ u) :
    ∫ v in (0:ℝ)..(sig x₀ β u.toNNReal : ℝ), g v.toNNReal =
      ∫ r in (0:ℝ)..u, (x₀ + β (sig x₀ β r.toNNReal)) * g (sig x₀ β r.toNNReal) := by
  by_cases hx : 0 < x₀
  · have hg0 : 0 < x₀ + β 0 := by rw [hβ0]; linarith
    have hsc := sig_cont hβ hb hg0
    have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := u)
      (f := fun y : ℝ => (sig x₀ β y.toNNReal : ℝ))
      (f' := fun y => x₀ + β (sig x₀ β y.toNNReal)) (g := fun v : ℝ => g v.toNNReal)
      ((NNReal.continuous_coe.comp (hsc.comp continuous_real_toNNReal)).continuousOn)
      (fun x hx => sig_deriv hβ hb hg0 x (by
        rw [min_eq_left hu] at hx; exact hx.1.le))
      ((continuous_const.add (hβ.comp (hsc.comp continuous_real_toNNReal))).continuousOn)
      ((hg.comp continuous_real_toNNReal).continuousOn)
    simp only [Function.comp, Real.toNNReal_coe, Real.toNNReal_zero, sig_zero hβ,
      NNReal.coe_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ => by ring
  · have hx0 : x₀ = 0 := le_antisymm (not_lt.1 hx) hx₀
    have hns : ¬ 0 < x₀ + β 0 := by rw [hβ0, hx0]; simp
    have hsig : ∀ t, sig x₀ β t = 0 := sig_of_not hns
    simp only [hsig, NNReal.coe_zero, intervalIntegral.integral_same, hβ0]
    simp [hx0]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℝ≥0 → Ω → ℝ}

noncomputable def clk (x₀ : ℝ) (X : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ≥0 :=
  EthierKurtz.feedbackClock x₀ (fun u => X 0 u w) t

lemma clk_eq_sig {x₀ : ℝ} {w : Ω} (hb : ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s))
    (t : ℝ≥0) : clk x₀ X t w = sig x₀ (fun v => X 0 v w) t := by
  unfold clk; rw [clock_eq, if_pos hb]

lemma clk_cont (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) (w : Ω) :
    Continuous (fun t => clk x₀ X t w) := by
  by_cases hb : ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)
  · simp_rw [clk_eq_sig hb]; exact sig_cont' (hc 0 w) hb
  · have : (fun t => clk x₀ X t w) = fun _ => 0 := by
      funext t; unfold clk; rw [clock_eq, if_neg hb]
    rw [this]; exact continuous_const

lemma clk_zero (hc : ∀ i w, Continuous (fun u => X i u w)) (x₀ : ℝ) (w : Ω) :
    clk x₀ X 0 w = 0 := by
  unfold clk; rw [clock_eq]; split_ifs
  · exact sig_zero (hc 0 w)
  · rfl

lemma clk_nonneg (hc : ∀ i w, Continuous (fun u => X i u w)) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {w : Ω}
    (h0 : X 0 0 w = 0) (t : ℝ≥0) : 0 ≤ x₀ + X 0 (clk x₀ X t w) w := by
  unfold clk; rw [clock_eq]; split_ifs with hb
  · exact sig_nonneg_g (hc 0 w) hb (by rw [h0]; simpa using hx₀) t
  · simpa [h0] using hx₀

lemma junkset_meas (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ : ℝ) : MeasurableSet {w | ¬ ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)} := by
  have : {w | ¬ ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)} =
      ⋃ n : ℕ, ⋂ k : ℕ, {w | (k : ℝ≥0) ∈ Sset x₀ (fun v => X 0 v w) n} := by
    ext w; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; exact junk_iff (hc 0 w)
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
    meas_mem (fun v w => X 0 v w) (hm 0) (hc 0) x₀ _ _

lemma clk_meas (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ : ℝ) (t : ℝ≥0) : Measurable (clk x₀ X t) := by
  apply measurable_of_Iio
  intro p
  rcases eq_zero_or_pos p with hp | hp
  · subst hp; simp
  set Jk := {w | ¬ ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)}
  have hset : clk x₀ X t ⁻¹' Iio p = Jk ∪ (Jkᶜ ∩ ⋃ d : ℚ,
      {w | (0 ≤ d ∧ (d : ℝ) < p) ∧ (d : ℝ).toNNReal ∉ Sset x₀ (fun v => X 0 v w) t}) := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion,
      mem_setOf_eq, Jk]
    by_cases hb : ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)
    · rw [clk_eq_sig hb, sig, sSup_lt_iff_rat (fun u hu u' hu' => Sset_down (hc 0 w) hu hu')
        (hb t) hp]
      constructor
      · rintro ⟨d, h0, h1, h2⟩; exact Or.inr ⟨fun h => h hb, d, ⟨h0, h1⟩, h2⟩
      · rintro (h | ⟨-, d, ⟨h0, h1⟩, h2⟩)
        · exact absurd hb h
        · exact ⟨d, h0, h1, h2⟩
    · have : clk x₀ X t w = 0 := by unfold clk; rw [clock_eq, if_neg hb]
      exact ⟨fun _ => Or.inl hb, fun _ => by rw [this]; exact hp⟩
  rw [hset]
  refine (junkset_meas hm hc x₀).union ((junkset_meas hm hc x₀).compl.inter
    (MeasurableSet.iUnion fun d => ?_))
  by_cases hd : 0 ≤ d ∧ (d : ℝ) < p
  · simp only [hd, true_and]
    exact (meas_mem (fun v w => X 0 v w) (hm 0) (hc 0) x₀ _ _).compl
  · simp only [hd, false_and, setOf_false, MeasurableSet.empty]

lemma Yp_joint (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ w₀ : ℝ) {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (fun w => Yp X x₀ w₀ (ρ w) w) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun v w => Yp X x₀ w₀ v w)
    (fun w => Yp_cont hc x₀ w₀ w) (fun v => Yp_meas hm v x₀ w₀)).comp (hρ.prodMk measurable_id)

lemma Gm_joint (hm : ∀ i u, Measurable (X i u)) (hc : ∀ i w, Continuous (fun u => X i u w))
    (x₀ w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f)
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (fun w => Gm X x₀ w₀ a f (ρ w) w) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun v w => Gm X x₀ w₀ a f v w)
    (fun w => Gm_cont hc x₀ w₀ a hf w) (fun v => Gm_meas hm hc x₀ w₀ a hf v)).comp
    (hρ.prodMk measurable_id)

/-- the pathwise identity for good paths -/
lemma path_id (hc : ∀ i w, Continuous (fun u => X i u w)) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (w₀ : ℝ)
    (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) {w : Ω} (h0 : X 0 0 w = 0)
    (hb : ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)) (s t : ℝ≥0) :
    f (Yp X x₀ w₀ (clk x₀ X t w) w) - f (Yp X x₀ w₀ (clk x₀ X s w) w) -
      ∫ u in (s : ℝ)..(t : ℝ), EthierKurtz.diffusionMatrixOperator (fun x i j => x 0 * a i j)
        (fun _ => 0) f (Yp X x₀ w₀ (clk x₀ X u.toNNReal w) w) =
      Gm X x₀ w₀ a f (sig x₀ (fun v => X 0 v w) t) w -
        Gm X x₀ w₀ a f (sig x₀ (fun v => X 0 v w) s) w := by
  set σ := sig x₀ (fun v => X 0 v w) with hσ
  have hsc : Continuous σ := sig_cont' (hc 0 w) hb
  have hLc : Continuous (fun v : ℝ≥0 => Lf a f (Yp X x₀ w₀ v w)) :=
    (Lf_cont hf a).comp (Yp_cont hc x₀ w₀ w)
  have hint : Continuous (fun r : ℝ => (x₀ + X 0 (σ r.toNNReal) w) *
      Lf a f (Yp X x₀ w₀ (σ r.toNNReal) w)) :=
    (continuous_const.add ((hc 0 w).comp (hsc.comp continuous_real_toNNReal))).mul
      (hLc.comp (hsc.comp continuous_real_toNNReal))
  have hfun : (fun u : ℝ => EthierKurtz.diffusionMatrixOperator (fun x i j => x 0 * a i j)
      (fun _ => 0) f (Yp X x₀ w₀ (clk x₀ X u.toNNReal w) w)) =
      fun r => (x₀ + X 0 (σ r.toNNReal) w) * Lf a f (Yp X x₀ w₀ (σ r.toNNReal) w) := by
    funext r
    rw [diffOp_eq a hf, Yp_coord0, clk_eq_sig hb]
  rw [hfun, ← intervalIntegral.integral_interval_sub_left (hint.intervalIntegrable 0 t)
    (hint.intervalIntegrable 0 s)]
  have hcov := fun (u : ℝ≥0) => clock_cov (hc 0 w) hb h0 hx₀ _ hLc (NNReal.coe_nonneg u)
  simp only [Real.toNNReal_coe] at hcov
  rw [← hcov t, ← hcov s, clk_eq_sig hb, clk_eq_sig hb]
  unfold Gm
  ring

lemma Gm_tau_bound (hc : ∀ i w, Continuous (fun u => X i u w)) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (w₀ : ℝ) (a : Fin 2 → Fin 2 → ℝ) {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) {B0 CL : ℝ}
    (hB0 : ∀ x, |f x| ≤ B0) (hCL : ∀ y : E2, |y 0 * Lf a f y| ≤ CL) {w : Ω} (h0 : X 0 0 w = 0)
    (hb : ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s)) (K x : ℝ≥0) :
    |Gm X x₀ w₀ a f (tauK x₀ X K x w) w| ≤ B0 + CL * x := by
  set σ := sig x₀ (fun v => X 0 v w) with hσ
  have hsc : Continuous σ := sig_cont' (hc 0 w) hb
  have htau : tauK x₀ X K x w = min (σ x) K := tauK_eq (hc 0 w) hb x K
  obtain ⟨x', hx', hσx'⟩ : ∃ x' ∈ Icc (0 : ℝ≥0) x, σ x' = min (σ x) K := by
    apply intermediate_value_Icc bot_le hsc.continuousOn
    rw [hσ, show (⊥ : ℝ≥0) = 0 from rfl, sig_zero (hc 0 w)]
    exact ⟨bot_le, min_le_left _ _⟩
  have hLc : Continuous (fun v : ℝ≥0 => Lf a f (Yp X x₀ w₀ v w)) :=
    (Lf_cont hf a).comp (Yp_cont hc x₀ w₀ w)
  have hcov := clock_cov (hc 0 w) hb h0 hx₀ _ hLc (NNReal.coe_nonneg x')
  simp only [Real.toNNReal_coe] at hcov
  have hI : |∫ r in (0:ℝ)..(x' : ℝ), (x₀ + X 0 (σ r.toNNReal) w) *
      Lf a f (Yp X x₀ w₀ (σ r.toNNReal) w)| ≤ CL * x := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (x' : ℝ))
      (C := CL) (f := fun r => (x₀ + X 0 (σ r.toNNReal) w) * Lf a f (Yp X x₀ w₀ (σ r.toNNReal) w))
      (fun r _ => by
        rw [Real.norm_eq_abs]
        have := hCL (Yp X x₀ w₀ (σ r.toNNReal) w)
        rwa [Yp_coord0] at this)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at this
    have hCL0 : 0 ≤ CL := (abs_nonneg _).trans (hCL 0)
    have : CL * (x' : ℝ) ≤ CL * x := mul_le_mul_of_nonneg_left (by exact_mod_cast hx'.2) hCL0
    linarith
  unfold Gm
  rw [htau, ← hσx', hcov]
  calc _ ≤ |f (Yp X x₀ w₀ (σ x') w)| + |∫ r in (0:ℝ)..(x' : ℝ), (x₀ + X 0 (σ r.toNNReal) w) *
      Lf a f (Yp X x₀ w₀ (σ r.toNNReal) w)| := abs_sub _ _
    _ ≤ _ := by linarith [hB0 (Yp X x₀ w₀ (σ x') w)]

theorem abstract_main {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin 2 → Fin 2 → ℝ}
    (hG : GoodProc P X a) (hzero : ∀ i, ∀ᵐ w ∂P, X i 0 w = 0) (x₀ w₀ : ℝ) (hx₀ : 0 ≤ x₀) :
    EthierKurtz.IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac (x₀ • e 0 + w₀ • e 1)) P (fun t w => Yp X x₀ w₀ (clk x₀ X t w) w) ∧
      ∀ᵐ w ∂P, ∀ t, 0 ≤ Yp X x₀ w₀ (clk x₀ X t w) w 0 := by
  have hm := hG.meas
  have hc := hG.cont
  have hgood : ∀ᵐ w ∂P, X 0 0 w = 0 ∧ ∀ s, BddAbove (Sset x₀ (fun v => X 0 v w) s) := by
    filter_upwards [hzero 0, junk_null hG (hzero 0) x₀] with w h1 h2 using ⟨h1, h2⟩
  refine ⟨⟨fun t => Yp_joint hm hc x₀ w₀ (clk_meas hm hc x₀ t), fun w =>
    (Yp_cont hc x₀ w₀ w).comp (clk_cont hc x₀ w), ?_, ?_⟩, ?_⟩
  · -- initial law
    have : (fun w => Yp X x₀ w₀ (clk x₀ X 0 w) w) =ᵐ[P] fun _ => x₀ • e 0 + w₀ • e 1 := by
      filter_upwards [hzero 0, hzero 1] with w h0 h1
      simp [clk_zero hc, Yp, h0, h1]
    rw [Measure.map_congr this, Measure.map_const, measure_univ, one_smul]
  · -- martingale identity
    intro f hf hfc s t hst k r hr h hh
    choose C hC using fun i => (hh i).2
    obtain ⟨B0, -, hB0⟩ := bdd_cont_cs hf.continuous hfc
    obtain ⟨CL, -, hCL⟩ := bdd_cont_cs (g := fun y : E2 => y 0 * Lf a f y)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.mul (Lf_cont hf a))
      (by simpa [Pi.mul_def] using (Lf_cs hfc a).mul_left (f := fun y : E2 => y 0))
    set Cw := ∏ i, max (C i) 0 with hCwdef
    have hCw : 0 ≤ Cw := Finset.prod_nonneg fun i _ => le_max_right _ _
    have hprodb : ∀ g : Fin k → E2, |∏ i, h i (g i)| ≤ Cw := fun g => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _)
        (fun i _ => (hC i (g i)).trans (le_max_left _ _))
    set W : ℕ → Ω → ℝ := fun K w => ∏ i, h i (Yp X x₀ w₀ (tauK x₀ X K (r i) w) w) with hW
    set F : ℕ → Ω → ℝ := fun K w => W K w *
      (Gm X x₀ w₀ a f (tauK x₀ X K t w) w - Gm X x₀ w₀ a f (tauK x₀ X K s w) w) with hF
    have hWF : ∀ (K : ℕ) (p : ℝ≥0),
        Measurable[Fq X p] (fun w => if tauK x₀ X K s w < p then W K w else 0) := by
      intro K p
      have : (fun w => if tauK x₀ X K s w < p then W K w else 0) = fun w =>
          if tauK x₀ X K s w < p then ∏ i, h i (Yp X x₀ w₀ (min (tauK x₀ X K (r i) w) p) w)
          else 0 := by
        funext w
        split_ifs with hlt
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [min_eq_left ((tauK_mono hc x₀ _ (hr i) w).trans hlt.le)]
        · rfl
      rw [this]
      exact Measurable.ite (tauK_opt hc x₀ _ s p)
        (Finset.measurable_prod _ fun i _ => (hh i).1.comp
          (Yp_stop_meas hc x₀ w₀ _ (min_tauK_meas hc x₀ _ _ p) fun w => min_le_right _ _))
        measurable_const
    have hF0 : ∀ K : ℕ, ∫ w, F K w ∂P = 0 := fun K =>
      grid hG x₀ w₀ hf hfc (K := (K : ℝ≥0)) (tauK x₀ X K s) (tauK x₀ X K t)
        (fun w => tauK_mono hc x₀ _ hst w) (fun w => tauK_le x₀ _ t w)
        (fun p => tauK_opt hc x₀ _ t p) (W K) hCw (fun w => hprodb _) (hWF K)
    have hlim := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
      (f := fun w => (f (Yp X x₀ w₀ (clk x₀ X t w) w) - f (Yp X x₀ w₀ (clk x₀ X s w) w) -
        ∫ u in (s : ℝ)..(t : ℝ), EthierKurtz.diffusionMatrixOperator (fun x i j => x 0 * a i j)
          (fun _ => 0) f (Yp X x₀ w₀ (clk x₀ X u.toNNReal w) w)) *
        ∏ i, h i (Yp X x₀ w₀ (clk x₀ X (r i) w) w))
      (fun _ => Cw * ((B0 + CL * t) + (B0 + CL * s)))
      (fun K => ((Finset.measurable_prod _ fun i _ => (hh i).1.comp
          (Yp_joint hm hc x₀ w₀ (tauK_meas hm hc x₀ _ _))).mul
        ((Gm_joint hm hc x₀ w₀ a hf (tauK_meas hm hc x₀ _ _)).sub
          (Gm_joint hm hc x₀ w₀ a hf (tauK_meas hm hc x₀ _ _)))).aestronglyMeasurable)
      (integrable_const _)
      (fun K => by
        filter_upwards [hgood] with w hw
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hprodb _) ?_ (abs_nonneg _) hCw
        have e1 := Gm_tau_bound hc hx₀ w₀ a hf hB0 hCL hw.1 hw.2 K t
        have e2 := Gm_tau_bound hc hx₀ w₀ a hf hB0 hCL hw.1 hw.2 K s
        linarith [abs_sub (Gm X x₀ w₀ a f (tauK x₀ X K t w) w)
          (Gm X x₀ w₀ a f (tauK x₀ X K s w) w)])
      (by
        filter_upwards [hgood] with w hw
        apply tendsto_const_nhds.congr'
        rw [EventuallyEq, eventually_atTop]
        refine ⟨⌈sig x₀ (fun v => X 0 v w) t⌉₊, fun K hK => ?_⟩
        have htK : ∀ x, x ≤ t → tauK x₀ X K x w = sig x₀ (fun v => X 0 v w) x := by
          intro x hx
          rw [show tauK x₀ X K x w = _ from tauK_eq (hc 0 w) hw.2 x K, min_eq_left]
          refine (sig_mono hw.2 hx).trans ((Nat.le_ceil _).trans ?_)
          exact_mod_cast hK
        simp only [hF, hW]
        rw [path_id hc hx₀ w₀ a hf hw.1 hw.2 s t, htK t le_rfl, htK s hst, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [htK (r i) ((hr i).trans hst), clk_eq_sig hw.2])
    simp_rw [hF0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · filter_upwards [hzero 0] with w h0
    intro t
    rw [Yp_coord0]
    exact clk_nonneg hc hx₀ h0 t

end assembly


-- ===== K2d_C.lean

section conc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma lincomb_gp {T S : Type*} {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) (Y : S → Ω → ℝ)
    (h : ∀ s, ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (idx : ι → T),
      ∀ w, Y s w = ∑ k, c k * Z (idx k) w) : IsGaussianProcess Y P := by
  apply hZ.of_isGaussianProcess
  intro s
  obtain ⟨ι, _, c, idx, hY⟩ := h s
  classical
  let L : ((Finset.univ.image idx) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ k, c k * x ⟨idx k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring }
  refine ⟨Finset.univ.image idx, LinearMap.toContinuousLinearMap L, fun w => ?_⟩
  rw [hY w]; rfl

variable (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ)

/-- the joint process -/
def Zp (p : (Fin 2 × Fin 3) × ℝ≥0) (w : Ω) : ℝ := B p.1.1 p.1.2 p.2 w

lemma gp_Z (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P) :
    IsGaussianProcess (Zp B) P := by
  refine ⟨fun I => ?_⟩
  classical
  set J := I.image Prod.snd
  have h1 : ∀ p : Fin 2 × Fin 3, HasGaussianLaw
      (fun w => J.restrict (fun t => B p.1 p.2 t w)) P := fun p =>
    (hB p.1 p.2).isGaussianProcess.hasGaussianLaw J
  have h2 : iIndepFun (fun (p : Fin 2 × Fin 3) w => J.restrict (fun t => B p.1 p.2 t w)) P :=
    hind.comp (fun _ path => J.restrict path) (fun _ => Finset.measurable_restrict _)
  have h3 := iIndepFun.hasGaussianLaw h1 h2
  let L : ((Fin 2 × Fin 3) → J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i => x i.1.1 ⟨i.1.2, Finset.mem_image_of_mem _ i.2⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  exact h3.map_fun (LinearMap.toContinuousLinearMap L)

lemma memLp_B (hB : ∀ r c, IsBrownianReal (B r c) P) (r : Fin 2) (c : Fin 3) (t : ℝ≥0) :
    MemLp (B r c t) 2 P :=
  ((hB r c).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

lemma mean_B (hB : ∀ r c, IsBrownianReal (B r c) P) (r : Fin 2) (c : Fin 3) (t : ℝ≥0) :
    ∫ w, B r c t w ∂P = 0 := (hB r c).integral_eval t

lemma mom_B [IsProbabilityMeasure P] (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (p p' : Fin 2 × Fin 3) (s t : ℝ≥0) :
    ∫ w, B p.1 p.2 s w * B p'.1 p'.2 t w ∂P = if p = p' then ((min s t : ℝ≥0) : ℝ) else 0 := by
  have hcov := covariance_eq_sub (memLp_B B hB p.1 p.2 s) (memLp_B B hB p'.1 p'.2 t)
  rw [mean_B B hB, mean_B B hB, mul_zero, sub_zero] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [← hcov]
  split_ifs with hp
  · subst hp; exact (hB p.1 p.2).covariance_eval s t
  · have hI := (hind.indepFun hp).comp (φ := fun path : ℝ≥0 → ℝ => path s)
      (ψ := fun path : ℝ≥0 → ℝ => path t) (measurable_pi_apply s : Measurable fun path : ℝ≥0 → ℝ => path s)
      (measurable_pi_apply t : Measurable fun path : ℝ≥0 → ℝ => path t)
    exact hI.covariance_eq_zero (memLp_B B hB p.1 p.2 s) (memLp_B B hB p'.1 p'.2 t)

lemma int_sum_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) (U V : ι → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 P) (hV : ∀ i, MemLp (V i) 2 P) :
    ∫ w, (∑ i, a i * U i w) * (∑ j, b j * V j w) ∂P =
      ∑ i, ∑ j, a i * b j * ∫ w, U i w * V j w ∂P := by
  have hint : ∀ i j, Integrable (fun w => U i w * V j w) P := fun i j => (hU i).integrable_mul (hV j)
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (hint i j).const_mul (a i * b j) |>.congr (ae_of_all _ fun w => by simp only; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ =>
    (hint i j).const_mul (a i * b j) |>.congr (ae_of_all _ fun w => by simp only; ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  congr 1; ext w; ring

noncomputable def kap (cc : Fin 2 → ℝ) (r : Fin 2) (u : ℝ≥0) : ℝ≥0 := (cc r * u).toNNReal

lemma kap_mono {cc : Fin 2 → ℝ} (hcc : ∀ r, 0 ≤ cc r) (r : Fin 2) {u v : ℝ≥0} (h : u ≤ v) :
    kap cc r u ≤ kap cc r v :=
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hcc r))

lemma kap_sub {cc : Fin 2 → ℝ} (hcc : ∀ r, 0 ≤ cc r) (r : Fin 2) (q h : ℝ≥0) :
    ((kap cc r (q + h) : ℝ) - kap cc r q) = cc r * h := by
  unfold kap
  rw [Real.coe_toNNReal _ (mul_nonneg (hcc r) (NNReal.coe_nonneg _)),
    Real.coe_toNNReal _ (mul_nonneg (hcc r) (NNReal.coe_nonneg _))]
  push_cast; ring

noncomputable def Xc (lam : Fin 2 → Fin 2 × Fin 3 → ℝ) (cc : Fin 2 → ℝ) (i : Fin 2) (u : ℝ≥0)
    (w : Ω) : ℝ :=
  ∑ p : Fin 2 × Fin 3, lam i p * B p.1 p.2 (kap cc p.1 u) w

noncomputable def ac (lam : Fin 2 → Fin 2 × Fin 3 → ℝ) (cc : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ p : Fin 2 × Fin 3, lam i p * lam j p * cc p.1

noncomputable def Dp (cc : Fin 2 → ℝ) (q h : ℝ≥0) (p : Fin 2 × Fin 3) (w : Ω) : ℝ :=
  B p.1 p.2 (kap cc p.1 (q + h)) w - B p.1 p.2 (kap cc p.1 q) w

lemma incr_Xc (lam : Fin 2 → Fin 2 × Fin 3 → ℝ) (cc : Fin 2 → ℝ) (q h : ℝ≥0) (w : Ω) (i : Fin 2) :
    incr (Xc B lam cc) q h w i = ∑ p, lam i p * Dp B cc q h p w := by
  simp only [incr, Xc, Dp, mul_sub, Finset.sum_sub_distrib]

theorem goodC [IsProbabilityMeasure P] (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hBm : ∀ r c t, Measurable (B r c t)) (hBc : ∀ r c w, Continuous (fun t => B r c t w))
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (lam : Fin 2 → Fin 2 × Fin 3 → ℝ) (cc : Fin 2 → ℝ) (hcc : ∀ r, 0 ≤ cc r) :
    GoodProc P (Xc B lam cc) (ac lam cc) ∧ ∀ i, ∀ᵐ w ∂P, Xc B lam cc i 0 w = 0 := by
  have hmem : ∀ r c t, MemLp (B r c t) 2 P := memLp_B B hB
  have hint : ∀ r c t, Integrable (B r c t) P := fun r c t => (hmem r c t).integrable one_le_two
  have hDm : ∀ q h p, MemLp (Dp B cc q h p) 2 P := fun q h p =>
    (hmem _ _ _).sub (hmem _ _ _)
  have hDmean : ∀ q h p, ∫ w, Dp B cc q h p w ∂P = 0 := by
    intro q h p
    simp only [Dp]
    rw [integral_sub (hint _ _ _) (hint _ _ _), mean_B B hB, mean_B B hB, sub_zero]
  have hmom := mom_B B hB hind
  have hii : ∀ (p p' : Fin 2 × Fin 3) (s t : ℝ≥0),
      Integrable (fun w => B p.1 p.2 s w * B p'.1 p'.2 t w) P := fun p p' s t =>
    (hmem _ _ _).integrable_mul (hmem _ _ _)
  have hDD : ∀ q h p p', ∫ w, Dp B cc q h p w * Dp B cc q h p' w ∂P =
      if p = p' then cc p.1 * h else 0 := by
    intro q h p p'
    have e : ∀ w, Dp B cc q h p w * Dp B cc q h p' w =
        (B p.1 p.2 (kap cc p.1 (q + h)) w * B p'.1 p'.2 (kap cc p'.1 (q + h)) w -
          B p.1 p.2 (kap cc p.1 (q + h)) w * B p'.1 p'.2 (kap cc p'.1 q) w) -
        (B p.1 p.2 (kap cc p.1 q) w * B p'.1 p'.2 (kap cc p'.1 (q + h)) w -
          B p.1 p.2 (kap cc p.1 q) w * B p'.1 p'.2 (kap cc p'.1 q) w) := fun w => by
      simp only [Dp]; ring
    simp_rw [e]
    rw [integral_sub (isub (hii _ _ _ _) (hii _ _ _ _)) (isub (hii _ _ _ _) (hii _ _ _ _)),
      integral_sub (hii _ _ _ _) (hii _ _ _ _), integral_sub (hii _ _ _ _) (hii _ _ _ _),
      hmom, hmom, hmom, hmom]
    split_ifs with hp
    · subst hp
      have hle := kap_mono hcc p.1 (le_self_add : q ≤ q + h)
      rw [min_self, min_self, min_eq_right hle, min_eq_left hle, ← kap_sub hcc p.1 q h]
      ring
    · ring
  have hDB : ∀ (q h : ℝ≥0) (p p' : Fin 2 × Fin 3) (v : ℝ≥0), v ≤ q →
      ∫ w, Dp B cc q h p w * B p'.1 p'.2 (kap cc p'.1 v) w ∂P = 0 := by
    intro q h p p' v hv
    have e : ∀ w, Dp B cc q h p w * B p'.1 p'.2 (kap cc p'.1 v) w =
        B p.1 p.2 (kap cc p.1 (q + h)) w * B p'.1 p'.2 (kap cc p'.1 v) w -
          B p.1 p.2 (kap cc p.1 q) w * B p'.1 p'.2 (kap cc p'.1 v) w := fun w => by
      simp only [Dp]; ring
    simp_rw [e]
    rw [integral_sub (hii _ _ _ _) (hii _ _ _ _), hmom, hmom]
    split_ifs with hp
    · subst hp
      have h1 := kap_mono hcc p.1 hv
      have h2 := kap_mono hcc p.1 (hv.trans le_self_add : v ≤ q + h)
      rw [min_eq_right h1, min_eq_right h2, sub_self]
    · ring
  have hincr_mem : ∀ q h i, MemLp (fun w => incr (Xc B lam cc) q h w i) 2 P := by
    intro q h i
    simp_rw [incr_Xc]
    exact memLp_finset_sum _ fun p _ => (hDm q h p).const_mul _
  have hX_mem : ∀ j v, MemLp (Xc B lam cc j v) 2 P := by
    intro j v
    exact memLp_finset_sum _ fun p _ => (hmem _ _ _).const_mul _
  have hincr_mean : ∀ q h i, ∫ w, incr (Xc B lam cc) q h w i ∂P = 0 := by
    intro q h i
    simp_rw [incr_Xc]
    rw [integral_finset_sum _ fun p _ => ((hDm q h p).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun p _ => by rw [integral_const_mul, hDmean, mul_zero]
  have hcov : ∀ q h i j, ∫ w, incr (Xc B lam cc) q h w i * incr (Xc B lam cc) q h w j ∂P =
      h * ac lam cc i j := by
    intro q h i j
    simp_rw [incr_Xc]
    rw [int_sum_mul _ _ _ _ (hDm q h) (hDm q h)]
    simp_rw [hDD, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold ac
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hGP : ∀ q h, IsGaussianProcess (Sum.elim (fun (i : Fin 2) w => incr (Xc B lam cc) q h w i)
      (fun (p : Fin 2 × Set.Iic q) w => Xc B lam cc p.1 p.2 w)) P := by
    intro q h
    apply lincomb_gp (gp_Z B hB hind)
    rintro (i | p)
    · refine ⟨(Fin 2 × Fin 3) × Bool, inferInstance,
        fun x => if x.2 then lam i x.1 else -lam i x.1,
        fun x => (x.1, if x.2 then kap cc x.1.1 (q + h) else kap cc x.1.1 q), fun w => ?_⟩
      simp only [Sum.elim_inl, incr_Xc, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
        Bool.false_eq_true, if_false, Zp, Dp]
      exact Finset.sum_congr rfl fun p _ => by ring
    · refine ⟨Fin 2 × Fin 3, inferInstance, lam p.1, fun p' => (p', kap cc p'.1 p.2),
        fun w => ?_⟩
      simp [Xc, Zp]
  have hGinc : ∀ q h i, HasGaussianLaw (fun w => incr (Xc B lam cc) q h w i) P :=
    fun q h i => (hGP q h).hasGaussianLaw_eval (Sum.inl i)
  have hac0 : ∀ i, 0 ≤ ac lam cc i i := fun i =>
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_self_nonneg _) (hcc _)
  -- third moments via the Gaussian law
  have hthird : ∀ q h i, ∫ w, |incr (Xc B lam cc) q h w i| ^ 3 ∂P =
      (∫ x, |x| ^ 3 ∂(gaussianReal 0 (ac lam cc i i).toNNReal)) * (h * Real.sqrt h) := by
    intro q h i
    have hlaw := (hGinc q h i).map_eq_gaussianReal
    rw [hincr_mean, variance_of_integral_eq_zero (hGinc q h i).aemeasurable (hincr_mean q h i)]
      at hlaw
    have hsq : ∫ w, incr (Xc B lam cc) q h w i ^ 2 ∂P = h * ac lam cc i i := by
      rw [← hcov q h i i]; simp_rw [sq]
    rw [hsq] at hlaw
    have hmap : Measure.map (fun x => Real.sqrt h * x) (gaussianReal 0 (ac lam cc i i).toNNReal) =
        gaussianReal 0 ((h : ℝ) * ac lam cc i i).toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (hac0 i),
        Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg h) (hac0 i)),
        Real.sq_sqrt (NNReal.coe_nonneg h)]
    calc ∫ w, |incr (Xc B lam cc) q h w i| ^ 3 ∂P
        = ∫ x, |x| ^ 3 ∂(Measure.map (fun w => incr (Xc B lam cc) q h w i) P) := by
          rw [integral_map (hGinc q h i).aemeasurable
            (by fun_prop : Continuous fun x : ℝ => |x| ^ 3).aestronglyMeasurable]
      _ = ∫ x, |x| ^ 3 ∂(Measure.map (fun x => Real.sqrt h * x)
            (gaussianReal 0 (ac lam cc i i).toNNReal)) := by rw [hlaw, hmap]
      _ = ∫ x, |Real.sqrt h * x| ^ 3 ∂(gaussianReal 0 (ac lam cc i i).toNNReal) := by
          rw [integral_map (by fun_prop) (by fun_prop : Continuous fun x : ℝ => |x| ^ 3).aestronglyMeasurable]
      _ = _ := by
          simp_rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [integral_const_mul]
          have : Real.sqrt h ^ 3 = h * Real.sqrt h := by
            rw [pow_succ, sq, Real.mul_self_sqrt (NNReal.coe_nonneg h)]
          rw [this]; ring
  refine ⟨⟨fun i u => Finset.measurable_sum _ fun p _ => measurable_const.mul (hBm _ _ _),
    fun i w => continuous_finset_sum _ fun p _ => continuous_const.mul ((hBc _ _ w).comp
      (continuous_real_toNNReal.comp (continuous_const.mul NNReal.continuous_coe))),
    fun q h => ?_, fun q h i => (hincr_mem q h i).integrable one_le_two, hincr_mean,
    fun q h i j => (hincr_mem q h i).integrable_mul (hincr_mem q h j), hcov,
    fun q h i => by
      have := ((hGinc q h i).memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow'
      simpa [Real.norm_eq_abs] using this,
    ⟨∑ i, ∫ x, |x| ^ 3 ∂(gaussianReal 0 (ac lam cc i i).toNNReal), fun q h i => by
      rw [hthird]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.single_le_sum (f := fun i => ∫ x, |x| ^ 3 ∂(gaussianReal 0 (ac lam cc i i).toNNReal))
        (fun j _ => integral_nonneg fun x => by positivity) (Finset.mem_univ i)⟩,
    fun i j => Finset.sum_congr rfl fun p _ => by ring⟩, fun i => ?_⟩
  · -- independence
    refine (hGP q h).indepFun_of_covariance_eq_zero (fun i => (hincr_mem q h i).aemeasurable)
      (fun p => (hX_mem _ _).aemeasurable) (fun i p => ?_)
    rw [covariance_eq_sub (hincr_mem q h i) (hX_mem _ _), hincr_mean, zero_mul, sub_zero]
    simp only [Pi.mul_apply]
    simp_rw [incr_Xc, Xc]
    rw [int_sum_mul _ _ _ (fun p' w => B p'.1 p'.2 (kap cc p'.1 p.2) w) (hDm q h)
      (fun p' => hmem _ _ _)]
    exact Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ => by
      rw [hDB q h p1 p2 p.2 p.2.2, mul_zero]
  · filter_upwards [ae_all_iff.2 fun p : Fin 2 × Fin 3 =>
      (hB p.1 p.2).eval_zero_ae_eq_zero] with w hw
    simp [Xc, kap, hw]

end conc


-- ===== K2d_F.lean

lemma int_xi {ρr : Measure (ℕ × ℕ)} [IsProbabilityMeasure ρr]
    (h1 : Integrable (fun k : ℕ × ℕ => (k.1 : ℝ) ^ 2) ρr)
    (h2 : Integrable (fun k : ℕ × ℕ => (k.2 : ℝ) ^ 2) ρr)
    (x y : ℕ × ℕ → ℝ) (hx : ∀ k, x k ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    (hy : ∀ k, y k ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) (c d : ℝ) (hc : c ^ 2 ≤ 1)
    (hd : d ^ 2 ≤ 1) : Integrable (fun k => (x k - c) * (y k - d)) ρr := by
  refine Integrable.mono' (g := fun k => 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + 2)
    (((h1.add h2).const_mul 2).add (integrable_const 2))
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have := hx k; have := hy k
  constructor <;> nlinarith [sq_nonneg (x k - c + (y k - d)), sq_nonneg (x k - c - (y k - d)),
    sq_nonneg (x k + c), sq_nonneg (y k + d)]

noncomputable def lamF (v : Fin 2 → Fin 2 → ℝ) (m : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (p : Fin 2 × Fin 3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (-(∑ a, v i a * (m p.1 a - if a = p.1 then 1 else 0)))
    (fun c => ∑ a, v i a * M p.1 a c) p.2

lemma lam_sum (v : Fin 2 → Fin 2 → ℝ) (m : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i))
    (hM : ∀ r a b, ∑ c, M r a c * M r b c =
      ∫ k : ℕ × ℕ, ((if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)) *
        ((if b = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if b = r then 1 else 0)) ∂ρ r -
      (m r a - if a = r then 1 else 0) * (m r b - if b = r then 1 else 0))
    (r i j : Fin 2) :
    ∑ c : Fin 3, lamF v m M i (r, c) * lamF v m M j (r, c) =
      ∫ k : ℕ × ℕ, (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r := by
  obtain ⟨h1, h2⟩ := hsecond r
  have hx1 : ∀ k : ℕ × ℕ, (k.1 : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := fun k => by
    nlinarith [sq_nonneg (k.2 : ℝ)]
  have hx2 : ∀ k : ℕ × ℕ, (k.2 : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := fun k => by
    nlinarith [sq_nonneg (k.1 : ℝ)]
  have hc : ∀ (P : Prop) [Decidable P], (if P then (1:ℝ) else 0) ^ 2 ≤ 1 := fun P _ => by
    split_ifs <;> norm_num
  set c0 : ℝ := if r = 0 then 1 else 0 with hc0
  set c1 : ℝ := if r = 1 then 1 else 0 with hc1
  have i00 := int_xi h1 h2 (fun k => (k.1 : ℝ)) (fun k => (k.1 : ℝ)) hx1 hx1 c0 c0 (hc _) (hc _)
  have i01 := int_xi h1 h2 (fun k => (k.1 : ℝ)) (fun k => (k.2 : ℝ)) hx1 hx2 c0 c1 (hc _) (hc _)
  have i10 := int_xi h1 h2 (fun k => (k.2 : ℝ)) (fun k => (k.1 : ℝ)) hx2 hx1 c1 c0 (hc _) (hc _)
  have i11 := int_xi h1 h2 (fun k => (k.2 : ℝ)) (fun k => (k.2 : ℝ)) hx2 hx2 c1 c1 (hc _) (hc _)
  have hexp : ∀ k : ℕ × ℕ, (v i 0 * ((k.1 : ℝ) - c0) + v i 1 * ((k.2 : ℝ) - c1)) *
      (v j 0 * ((k.1 : ℝ) - c0) + v j 1 * ((k.2 : ℝ) - c1)) =
      (v i 0 * v j 0 * (((k.1 : ℝ) - c0) * ((k.1 : ℝ) - c0)) +
        v i 0 * v j 1 * (((k.1 : ℝ) - c0) * ((k.2 : ℝ) - c1))) +
      (v i 1 * v j 0 * (((k.2 : ℝ) - c1) * ((k.1 : ℝ) - c0)) +
        v i 1 * v j 1 * (((k.2 : ℝ) - c1) * ((k.2 : ℝ) - c1))) := fun k => by ring
  simp_rw [hexp]
  rw [integral_add (iadd (i00.const_mul _) (i01.const_mul _)) (iadd (i10.const_mul _)
    (i11.const_mul _)), integral_add (i00.const_mul _) (i01.const_mul _),
    integral_add (i10.const_mul _) (i11.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have e00 := hM r 0 0
  have e01 := hM r 0 1
  have e10 := hM r 1 0
  have e11 := hM r 1 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_two, lamF, Fin.cases_zero, Fin.cases_succ] at *
  fin_cases r <;> simp [hc0, hc1] at e00 e01 e10 e11 ⊢ <;>
    linear_combination (v i 0 * v j 0) * e00 + (v i 0 * v j 1) * e01 + (v i 1 * v j 0) * e10 +
      (v i 1 * v j 1) * e11


end K2d

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff
open EthierKurtz

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i))
    (m : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ i, m i 0 = ∫ k, (k.1 : ℝ) ∂ρ i)
    (hm' : ∀ i, m i 1 = ∫ k, (k.2 : ℝ) ∂ρ i)
    (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0)
    (B : Fin 2 → Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ r c, IsBrownianReal (B r c) P)
    (hBm : ∀ r c t, Measurable (B r c t))
    (hBc : ∀ r c w, Continuous (fun t => B r c t w))
    (hind : iIndepFun (fun (rc : Fin 2 × Fin 3) w (t : ℝ≥0) => B rc.1 rc.2 t w) P)
    (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ r a b, ∑ c, M r a c * M r b c =
      ∫ k : ℕ × ℕ, ((if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)) *
        ((if b = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if b = r then 1 else 0)) ∂ρ r -
      (m r a - if a = r then 1 else 0) * (m r b - if b = r then 1 else 0)) :
    let v := fun i : Fin 2 => if i = 0 then ν else μ
    let α := fun (r i j : Fin 2) => ∫ k : ℕ × ℕ,
      (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let a := fun i j => (rate 0 * μ 1 * α 0 i j - rate 1 * μ 0 * α 1 i j) / d
    let initial : EuclideanSpace ℝ (Fin 2) :=
      (ν 0 * z 0 + ν 1 * z 1) • EuclideanSpace.single 0 1 +
      (μ 0 * z 0 + μ 1 * z 1) • EuclideanSpace.single 1 1
    let cc := fun r : Fin 2 => if r = 0 then rate 0 * μ 1 / d else -(rate 1 * μ 0 / d)
    let Γ := fun (a : Fin 2) (u : ℝ≥0) (w : Ω) => ∑ r : Fin 2,
      ((∑ c : Fin 2, M r a c * B r c.succ (Real.toNNReal (cc r * u)) w) -
        (m r a - if a = r then 1 else 0) * B r 0 (Real.toNNReal (cc r * u)) w)
    let β := fun (u : ℝ≥0) (w : Ω) => ∑ a : Fin 2, ν a * Γ a u w
    let γ := fun (u : ℝ≥0) (w : Ω) => ∑ a : Fin 2, μ a * Γ a u w
    let x₀ : ℝ := ν 0 * z 0 + ν 1 * z 1
    let w₀ : ℝ := μ 0 * z 0 + μ 1 * z 1
    let V := fun (t : ℝ≥0) (w : Ω) =>
      (x₀ + β (feedbackClock x₀ (fun u => β u w) t) w) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (w₀ + γ (feedbackClock x₀ (fun u => β u w) t) w) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac initial) P V ∧
      ∀ᵐ w ∂P, ∀ t, 0 ≤ V t w 0 := by
  intro v α d a initial cc Γ β γ x₀ w₀ V
  have hd : d = ν 0 * μ 1 - μ 0 * ν 1 := rfl
  have hcc : ∀ r, 0 ≤ cc r := by
    have hr0 := hrate 0
    have hr1 := hrate 1
    have hn0 := hνpos 0
    have hn1 := hνpos 1
    have hμ0 : μ 0 ≠ 0 := by intro h; rw [h] at hμsign; simp at hμsign
    intro r
    simp only [cc]
    rcases lt_or_gt_of_ne hμ0 with h0 | h0
    · have h1 : 0 < μ 1 := by nlinarith
      have hdpos : 0 < d := by rw [hd]; nlinarith
      split_ifs
      · positivity
      · have : rate 1 * μ 0 / d < 0 := div_neg_of_neg_of_pos (by nlinarith) hdpos
        linarith
    · have h1 : μ 1 < 0 := by nlinarith
      have hdneg : d < 0 := by rw [hd]; nlinarith
      split_ifs
      · exact (div_pos_of_neg_of_neg (by nlinarith) hdneg).le
      · have : rate 1 * μ 0 / d < 0 := div_neg_of_pos_of_neg (by positivity) hdneg
        linarith
  set lam := K2d.lamF v m M with hlam
  have hβ : ∀ u w, β u w = K2d.Xc B lam cc 0 u w := by
    intro u w
    simp only [β, Γ, K2d.Xc, hlam, K2d.lamF, K2d.kap, v, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_two, Fin.cases_zero, Fin.cases_succ]
    simp
    ring
  have hγ : ∀ u w, γ u w = K2d.Xc B lam cc 1 u w := by
    intro u w
    simp only [γ, Γ, K2d.Xc, hlam, K2d.lamF, K2d.kap, v, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_two, Fin.cases_zero, Fin.cases_succ]
    simp
    ring
  have ha : K2d.ac lam cc = fun i j => a i j := by
    funext i j
    have e : ∀ r, ∑ c : Fin 3, lam i (r, c) * lam j (r, c) * cc r = cc r * α r i j := by
      intro r
      rw [← Finset.sum_mul, hlam, K2d.lam_sum v m M ρ hsecond hM r i j]
      ring
    simp only [K2d.ac, Fintype.sum_prod_type, e, Fin.sum_univ_two]
    simp only [a, cc]
    simp
    ring
  have hx₀ : 0 ≤ x₀ :=
    add_nonneg (mul_nonneg (hνpos 0).le (z 0).2) (mul_nonneg (hνpos 1).le (z 1).2)
  obtain ⟨hG, hz⟩ := K2d.goodC B hB hBm hBc hind lam cc hcc
  have hm := K2d.abstract_main hG hz x₀ w₀ hx₀
  rw [ha] at hm
  have hX0 : ∀ w, (fun u => K2d.Xc B lam cc 0 u w) = fun u => β u w :=
    fun w => funext fun u => (hβ u w).symm
  have key : ∀ t w, K2d.Yp (K2d.Xc B lam cc) x₀ w₀ (K2d.clk x₀ (K2d.Xc B lam cc) t w) w =
      V t w := by
    intro t w
    simp only [K2d.Yp, K2d.clk, hX0, K2d.e, V]
    rw [← hβ, ← hγ]
  have hinit : x₀ • K2d.e 0 + w₀ • K2d.e 1 = initial := rfl
  simp only [key, hinit] at hm
  exact hm
