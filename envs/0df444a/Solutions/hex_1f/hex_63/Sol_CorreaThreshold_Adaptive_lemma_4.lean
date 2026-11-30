-- Prove2me | solution 1 for CorreaThreshold.Adaptive.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T15:32:54.826383+00:00
-- url     : https://prove2.me/submissions/db71bd2c-78c6-4ab2-9046-4c643ab38b41

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting
import Theorems.hex_a4.hex_44.Thm_CorreaThreshold_Adaptive_quantile_sandwich

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open CorreaThreshold.Adaptive

private lemma l4_finv_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty := by
  have hev : ∀ᶠ x in atTop, p < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp)
  obtain ⟨x, hx⟩ := (hev.and (eventually_ge_atTop 0)).exists
  exact ⟨x, hx.2, hx.1.le⟩

private lemma l4_finv_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ Finv μ p := by
  unfold Finv
  by_cases h : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty
  · exact le_csInf h (fun x hx => hx.1)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private lemma l4_finv_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : 0 ≤ Finv μ p ∧ p ≤ cdf μ (Finv μ p) := by
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}
  have hne : S.Nonempty := l4_finv_nonempty μ hp
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hnonneg : 0 ≤ Finv μ p := l4_finv_nonneg μ p
  refine ⟨hnonneg, ?_⟩
  have hrc : ContinuousWithinAt (cdf μ) (Set.Ici (Finv μ p)) (Finv μ p) :=
    (cdf μ).right_continuous _
  have hT : Tendsto (cdf μ) (𝓝[>] (Finv μ p)) (𝓝 (cdf μ (Finv μ p))) :=
    hrc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
  exact le_trans hs.2 (monotone_cdf μ hsx.le)

private lemma l4_finv_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p r : ℝ}
    (hpr : p ≤ r) (hr : r < 1) : Finv μ p ≤ Finv μ r := by
  apply le_csInf (l4_finv_nonempty μ hr)
  intro x hx
  exact csInf_le ⟨0, fun y hy => hy.1⟩ ⟨hx.1, hpr.trans hx.2⟩

private lemma l4_lt_finv_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p t : ℝ}
    (hp : p < 1) (ht : 0 ≤ t) : t < Finv μ p ↔ cdf μ t < p := by
  constructor
  · intro h
    have hnot := notMem_of_lt_csInf h ⟨0, fun x hx => hx.1⟩
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
    exact hnot ht
  · intro h
    have hle : t ≤ Finv μ p := by
      apply le_csInf (l4_finv_nonempty μ hp)
      intro s hs
      by_contra! hst
      have := monotone_cdf μ hst.le
      linarith [hs.2]
    rcases hle.eq_or_lt with heq | hlt
    · subst t
      exact ((not_le.mpr h) (l4_finv_mem μ hp).2).elim
    · exact hlt

private lemma l4_finv_eq_zero_of_one_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 < p) : Finv μ p = 0 := by
  have hS : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hx⟩
    exact (not_le.mpr (lt_of_le_of_lt (cdf_le_one μ x) hp)) hx
  simp [Finv, hS]

private lemma l4_measurable_finv (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (Finv μ) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : 0 ≤ t
  · have hset : Finv μ ⁻¹' Ioi t =
        (Ioi (cdf μ t) ∩ Iio 1) ∪ (if t < Finv μ 1 then {1} else ∅) := by
      ext p
      by_cases hp : t < Finv μ 1
      · simp only [hp, if_true]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, l4_lt_finv_iff μ hp1 ht, hp1, hp1.ne]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, l4_finv_eq_zero_of_one_lt μ hp1, (show ¬ p < 1 by linarith),
            hp1.ne', (not_lt_of_ge ht)]
      · simp only [hp, if_false]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, l4_lt_finv_iff μ hp1 ht, hp1]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, l4_finv_eq_zero_of_one_lt μ hp1, (show ¬ p < 1 by linarith),
            (not_lt_of_ge ht)]
    rw [hset]
    exact (measurableSet_Ioi.inter measurableSet_Iio).union
      (by split_ifs <;> measurability)
  · have hset : Finv μ ⁻¹' Ioi t = Set.univ := by
      apply eq_univ_of_forall
      intro p
      exact (not_le.mp ht).trans_le (l4_finv_nonneg μ p)
    rw [hset]
    exact MeasurableSet.univ

private lemma l4_quantile_level_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Ioc 0 1) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p} =
      if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t) := by
  have ha : 1 - q < 1 := by linarith [hq.1]
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (l4_measurable_finv μ))]
  split_ifs with h
  · have hset : {p : ℝ | t < Finv μ p} ∩ Ico (1 - q) 1 = Ico (1 - q) 1 := by
      apply inter_eq_right.mpr
      intro p hp
      exact h.trans_le (l4_finv_mono μ hp.1 hp.2)
    rw [hset, Real.volume_Ico]
    congr 1
    ring
  · have htτ : tauQ μ q ≤ t := le_of_not_gt h
    have haF : 1 - q ≤ cdf μ t := by
      exact (l4_finv_mem μ ha).2.trans (monotone_cdf μ htτ)
    have hset : {p : ℝ | t < Finv μ p} ∩ Ico (1 - q) 1 = Ioo (cdf μ t) 1 := by
      ext p
      by_cases hp : p < 1
      · simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ico, mem_Ioo]
        rw [l4_lt_finv_iff μ hp ht.le]
        constructor
        · rintro ⟨hF, -, h1⟩
          exact ⟨hF, h1⟩
        · rintro ⟨hF, h1⟩
          exact ⟨hF, haF.trans hF.le, h1⟩
      · have hpnot : p ∉ Ico (1 - q) 1 := fun hmem => hp hmem.2
        simp [hpnot, hp, mem_Ioo]
    have htail : μ (Ioi t) = ENNReal.ofReal (1 - cdf μ t) := by
      have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
      rwa [measure_cdf] at hmeasure
    rw [hset, Real.volume_Ioo, htail]

private lemma l4_Rq_eq_layercake (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    Rq μ q = ∫⁻ t in Ioi 0,
      (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p} := by
  let f : ℝ → ENNReal := Set.indicator (Ico (1 - q) 1) (fun p => ENNReal.ofReal (Finv μ p))
  have hmem (θ : ℝ) : 1 - θ ∈ Ico (1 - q) 1 ↔ θ ∈ Ioc 0 q := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hreflect := (volume.measurePreserving_sub_left (1 : ℝ)).lintegral_comp_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding f
  have hR : Rq μ q = ∫⁻ p in Ico (1 - q) 1, ENNReal.ofReal (Finv μ p) := by
    calc
      Rq μ q = ∫⁻ θ in Ioc 0 q, ENNReal.ofReal (Finv μ (1 - θ)) := rfl
      _ = ∫⁻ θ, f (1 - θ) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        apply lintegral_congr
        intro θ
        simp [f, Set.indicator_apply, hmem]
      _ = ∫⁻ p, f p := hreflect
      _ = ∫⁻ p in Ico (1 - q) 1, ENNReal.ofReal (Finv μ p) := by
        simpa only [f] using
          (lintegral_indicator (μ := volume) measurableSet_Ico
            (fun p => ENNReal.ofReal (Finv μ p)))
  rw [hR]
  exact lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall (fun p => l4_finv_nonneg μ p))
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ico
      (fun _ hp _ hr hpr => l4_finv_mono μ hpr hr.2))

private lemma l4_Rq_eq_tau_add_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Ioc 0 1) :
    ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) = Rq μ q := by
  have htail (t : ℝ) : μ (Ioi t) = ENNReal.ofReal (1 - cdf μ t) := by
    have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
    rwa [measure_cdf] at hmeasure
  by_cases hzero : tauQ μ q = 0
  · simp only [hzero, ENNReal.ofReal_zero, mul_zero, zero_add]
    rw [l4_Rq_eq_layercake]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [l4_quantile_level_measure μ hq ht, if_neg (by
      have ht0 : 0 ≤ t := (show 0 < t from ht).le
      simpa [hzero] using not_lt_of_ge ht0), htail]
  · have hpos : 0 < tauQ μ q := lt_of_le_of_ne (l4_finv_nonneg μ _) (Ne.symm hzero)
    rw [l4_Rq_eq_layercake]
    have hcross : (fun t => (volume.restrict (Ico (1 - q) 1)) {p : ℝ | t < Finv μ p}) =ᵐ[
        volume.restrict (Ioi 0)]
        (fun t => if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact l4_quantile_level_measure μ hq ht
    rw [lintegral_congr_ae hcross, ← Ioo_union_Ici_eq_Ioi hpos,
      lintegral_union measurableSet_Ici]
    · have hfirst : ∫⁻ t in Ioo 0 (tauQ μ q),
          (if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) =
          ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => if_pos ht.2),
          setLIntegral_const, Real.volume_Ioo, sub_zero]
      have hsecond : ∫⁻ t in Ici (tauQ μ q),
          (if t < tauQ μ q then ENNReal.ofReal q else μ (Ioi t)) =
          ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) := by
        rw [← Measure.restrict_congr_set (μ := volume) Ioi_ae_eq_Ici]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have htτ : tauQ μ q ≤ t := (show tauQ μ q < t from ht).le
        rw [if_neg (not_lt_of_ge htτ), htail]
      rw [hfirst, hsecond]
    · exact Set.disjoint_left.mpr (fun t ht hτ => (not_lt_of_ge hτ) ht.2)

private lemma l4_unif01_univ : unif01 Set.univ = 1 := by
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance : IsProbabilityMeasure unif01 := ⟨l4_unif01_univ⟩

private lemma l4_unif01_Iic {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    unif01 (Iic s) = ENNReal.ofReal s := by
  have hset : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hus, hu0, -⟩
      exact ⟨hu0, hus⟩
    · rintro ⟨hu0, hus⟩
      exact ⟨hus, hu0, hus.trans hs1⟩
  rw [unif01, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero]

private lemma l4_lintegral_Ioi_id (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∫⁻ x in Ioi τ, ENNReal.ofReal x ∂μ =
      μ (Ioi τ) * ENNReal.ofReal τ + ∫⁻ t in Ioi τ, μ (Ioi t) := by
  rw [lintegral_eq_lintegral_meas_lt]
  · have hcross : (fun t => (μ.restrict (Ioi τ)) {x : ℝ | t < x}) =ᵐ[
        volume.restrict (Ioi 0)] (fun t => if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmeas : MeasurableSet {x : ℝ | t < x} := measurableSet_lt measurable_const measurable_id
      rw [Measure.restrict_apply hmeas]
      split_ifs with h
      · congr 1
        apply inter_eq_right.mpr
        intro x hx
        exact h.trans_lt (show τ < x from hx)
      · congr 1
        ext x
        simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ioi]
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, (not_le.mp h).trans hx⟩⟩
    rw [lintegral_congr_ae hcross, ← Ioc_union_Ioi_eq_Ioi hτ,
      lintegral_union measurableSet_Ioi]
    · have hfirst : ∫⁻ t in Ioc 0 τ, (if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) =
          μ (Ioi τ) * ENNReal.ofReal τ := by
        rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht => if_pos ht.2),
          setLIntegral_const, Real.volume_Ioc, sub_zero]
      have hsecond : ∫⁻ t in Ioi τ, (if t ≤ τ then μ (Ioi τ) else μ (Ioi t)) =
          ∫⁻ t in Ioi τ, μ (Ioi t) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact if_neg (not_le.mpr (show τ < t from ht))
      rw [hfirst, hsecond]
    · exact Set.disjoint_left.mpr (fun t ht hτt => (not_le.mpr (show τ < t from hτt)) ht.2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hτ.trans (show τ < x from hx).le
  · exact measurable_id.aemeasurable

private lemma l4_quantile_tie_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    μ {tauQ μ q} * unif01 (Iic (sProb μ q)) =
      ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
  let a := μ (Ioi (tauQ μ q))
  let m := μ {tauQ μ q}
  have hqs := quantile_sandwich μ hμ q hq
  have hset : ({tauQ μ q} : Set ℝ) ∪ Ioi (tauQ μ q) = Ici (tauQ μ q) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint ({tauQ μ q} : Set ℝ) (Ioi (tauQ μ q)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have heq : x = tauQ μ q := hx
    have hlt : tauQ μ q < x := hx'
    subst x
    exact (lt_irrefl _ hlt)
  have hIci : μ (Ici (tauQ μ q)) = m + a := by
    rw [← hset, measure_union hdisj measurableSet_Ioi]
  have haq : a.toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqs.2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  have hle : ENNReal.ofReal q ≤ m + a := by
    rw [← hIci]
    exact hqs.1
  have htop : m + a ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hqa : q ≤ m.toReal + a.toReal := by
    have h := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_ofReal hq.1.le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  by_cases hm : m = 0
  · have hqa0 : q ≤ a.toReal := by
      simpa only [hm, ENNReal.toReal_zero, zero_add] using hqa
    have hqeq : q = a.toReal := le_antisymm hqa0 haq
    change m * unif01 (Iic (sProb μ q)) = ENNReal.ofReal (q - a.toReal)
    rw [hm, zero_mul, hqeq, sub_self, ENNReal.ofReal_zero]
  · have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm (measure_ne_top _ _)
    have hnum0 : 0 ≤ q - a.toReal := sub_nonneg.mpr haq
    have hnum : q - a.toReal ≤ m.toReal := by linarith
    have hs0 : 0 ≤ sProb μ q := by
      change 0 ≤ (q - a.toReal) / m.toReal
      exact div_nonneg hnum0 hmpos.le
    have hs1 : sProb μ q ≤ 1 := by
      change (q - a.toReal) / m.toReal ≤ 1
      exact (div_le_one hmpos).mpr hnum
    calc
      m * unif01 (Iic (sProb μ q)) = m * ENNReal.ofReal ((q - a.toReal) / m.toReal) := by
        rw [l4_unif01_Iic hs0 hs1]
        rfl
      _ = ENNReal.ofReal m.toReal * ENNReal.ofReal ((q - a.toReal) / m.toReal) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (m.toReal * ((q - a.toReal) / m.toReal)) := by
        rw [ENNReal.ofReal_mul hmpos.le]
      _ = ENNReal.ofReal (q - a.toReal) := by
        congr 1
        field_simp [hmpos.ne']

private lemma l4_stopQ_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    (μ.prod unif01) {p : ℝ × ℝ | stopQ μ q p.1 p.2} = ENNReal.ofReal q := by
  have hset : {p : ℝ × ℝ | stopQ μ q p.1 p.2} =
      (Ioi (tauQ μ q)) ×ˢ Set.univ ∪ ({tauQ μ q} : Set ℝ) ×ˢ Iic (sProb μ q) := by
    ext ⟨x, u⟩
    simp [stopQ]
  have hdisj : Disjoint ((Ioi (tauQ μ q)) ×ˢ (Set.univ : Set ℝ))
      (({tauQ μ q} : Set ℝ) ×ˢ Iic (sProb μ q)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x, u⟩ hx hx'
    have hlt : tauQ μ q < x := hx.1
    have heq : x = tauQ μ q := hx'.1
    subst x
    exact (lt_irrefl _ hlt)
  rw [hset, measure_union hdisj ((measurableSet_singleton _).prod measurableSet_Iic),
    Measure.prod_prod, Measure.prod_prod, l4_unif01_univ, mul_one, l4_quantile_tie_mass μ hμ hq]
  have haq : (μ (Ioi (tauQ μ q))).toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (quantile_sandwich μ hμ q hq).2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  calc
    μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
        ENNReal.ofReal (μ (Ioi (tauQ μ q))).toReal +
          ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
      rw [ENNReal.ofReal_toReal (measure_ne_top μ (Ioi (tauQ μ q)))]
    _ = ENNReal.ofReal ((μ (Ioi (tauQ μ q))).toReal +
          (q - (μ (Ioi (tauQ μ q))).toReal)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr haq)]
    _ = ENNReal.ofReal q := by
      congr 1
      ring

private lemma l4_measurableSet_stopQ (μ : Measure ℝ) (q : ℝ) :
    MeasurableSet {p : ℝ × ℝ | stopQ μ q p.1 p.2} := by
  unfold stopQ
  measurability

private lemma l4_stopQ_reward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Ioc 0 1) :
    ∫⁻ p, Set.indicator {p : ℝ × ℝ | stopQ μ q p.1 p.2} (fun p => ENNReal.ofReal p.1) p
        ∂(μ.prod unif01) = Rq μ q := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | stopQ μ q p.1 p.2}
  have hS : MeasurableSet S := l4_measurableSet_stopQ μ q
  have hg : Measurable (fun p : ℝ × ℝ => S.indicator (fun p => ENNReal.ofReal p.1) p) :=
    measurable_fst.ennreal_ofReal.indicator hS
  rw [lintegral_prod _ hg.aemeasurable]
  have hinner (x : ℝ) :
      ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
        if tauQ μ q < x then ENNReal.ofReal x
        else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
    by_cases hx : tauQ μ q < x
    · calc
        ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
            ∫⁻ _u, ENNReal.ofReal x ∂unif01 := by
          apply lintegral_congr
          intro u
          simp [S, stopQ, hx]
        _ = if tauQ μ q < x then ENNReal.ofReal x
            else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
          simp [hx]
    · by_cases hxτ : x = tauQ μ q
      · calc
          ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
              ∫⁻ u, (Iic (sProb μ q)).indicator (fun _ => ENNReal.ofReal x) u ∂unif01 := by
            apply lintegral_congr
            intro u
            by_cases hu : u ≤ sProb μ q <;>
              simp [S, stopQ, hxτ, hu]
          _ = ENNReal.ofReal x * unif01 (Iic (sProb μ q)) := by
            rw [lintegral_indicator measurableSet_Iic, setLIntegral_const]
          _ = if tauQ μ q < x then ENNReal.ofReal x
              else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
            simp [hxτ]
      · calc
          ∫⁻ u, S.indicator (fun p => ENNReal.ofReal p.1) (x, u) ∂unif01 =
              ∫⁻ _u, (0 : ENNReal) ∂unif01 := by
            apply lintegral_congr
            intro u
            simp [S, stopQ, hx, hxτ]
          _ = 0 := lintegral_zero
          _ = if tauQ μ q < x then ENNReal.ofReal x
              else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0 := by
            simp [hx, hxτ]
  simp_rw [hinner]
  have houter : (fun x => if tauQ μ q < x then ENNReal.ofReal x
      else if x = tauQ μ q then ENNReal.ofReal x * unif01 (Iic (sProb μ q)) else 0) =
      (fun x => (Ioi (tauQ μ q)).indicator (fun x => ENNReal.ofReal x) x +
        ({tauQ μ q} : Set ℝ).indicator
          (fun _ => ENNReal.ofReal (tauQ μ q) * unif01 (Iic (sProb μ q))) x) := by
    funext x
    by_cases hx : tauQ μ q < x
    · simp [hx, ne_of_gt hx]
    · by_cases hxτ : x = tauQ μ q <;> simp [hx, hxτ]
  have hmeas1 : Measurable ((Ioi (tauQ μ q)).indicator (fun x : ℝ => ENNReal.ofReal x)) :=
    measurable_id.ennreal_ofReal.indicator measurableSet_Ioi
  rw [houter, lintegral_add_left hmeas1,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator (measurableSet_singleton _),
    setLIntegral_const, l4_lintegral_Ioi_id μ (τ := tauQ μ q) (l4_finv_nonneg μ _)]
  have htie := l4_quantile_tie_mass μ hμ hq
  have haq : (μ (Ioi (tauQ μ q))).toReal ≤ q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (quantile_sandwich μ hμ q hq).2.1
    rwa [ENNReal.toReal_ofReal hq.1.le] at h
  have hsum : μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
      ENNReal.ofReal q := by
    calc
      μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) =
          ENNReal.ofReal (μ (Ioi (tauQ μ q))).toReal +
            ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top μ (Ioi (tauQ μ q)))]
      _ = ENNReal.ofReal ((μ (Ioi (tauQ μ q))).toReal +
            (q - (μ (Ioi (tauQ μ q))).toReal)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr haq)]
      _ = ENNReal.ofReal q := by
        congr 1
        ring
  calc
    μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * unif01 (Iic (sProb μ q)) * μ {tauQ μ q} =
      μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * (μ {tauQ μ q} * unif01 (Iic (sProb μ q))) := by ring
    _ = μ (Ioi (tauQ μ q)) * ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) +
        ENNReal.ofReal (tauQ μ q) * ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal) := by
      rw [htie]
    _ = (μ (Ioi (tauQ μ q)) + ENNReal.ofReal (q - (μ (Ioi (tauQ μ q))).toReal)) *
        ENNReal.ofReal (tauQ μ q) + (∫⁻ t in Ioi (tauQ μ q), μ (Ioi t)) := by ring
    _ = ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), μ (Ioi t) := by rw [hsum]
    _ = ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) +
        ∫⁻ t in Ioi (tauQ μ q), ENNReal.ofReal (1 - cdf μ t) := by
      apply congrArg (ENNReal.ofReal q * ENNReal.ofReal (tauQ μ q) + ·)
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      have hmeasure := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) t
      rwa [measure_cdf] at hmeasure
    _ = Rq μ q := l4_Rq_eq_tau_add_tail μ hq

/-! ## Step A: first-step decomposition of the rule value -/

open Classical in
private lemma l4_firstReward_succ {k : ℕ} (stop : Fin (k + 1) → Prop) (x : Fin (k + 1) → ℝ) :
    firstReward stop x =
      if stop 0 then x 0 else firstReward (fun j => stop j.succ) (Fin.tail x) := by
  classical
  unfold firstReward
  by_cases h0 : stop 0
  · have hne : (Finset.univ.filter stop).Nonempty := ⟨0, by simp [h0]⟩
    rw [dif_pos hne, if_pos h0]
    congr 1
    exact le_antisymm (Finset.min'_le _ _ (by simp [h0])) (Fin.zero_le _)
  · rw [if_neg h0]
    have hS : Finset.univ.filter stop =
        (Finset.univ.filter (fun j : Fin k => stop j.succ)).map (Fin.succEmb k) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp
    by_cases hT : (Finset.univ.filter (fun j : Fin k => stop j.succ)).Nonempty
    · have hne : (Finset.univ.filter stop).Nonempty := by
        rw [hS]; exact hT.map
      rw [dif_pos hne, dif_pos hT]
      have hmin : (Finset.univ.filter stop).min' hne =
          ((Finset.univ.filter (fun j : Fin k => stop j.succ)).min' hT).succ := by
        apply le_antisymm
        · apply Finset.min'_le
          rw [hS]
          exact Finset.mem_map_of_mem _ (Finset.min'_mem _ hT)
        · have hm : (Finset.univ.filter stop).min' hne ∈ Finset.univ.filter stop :=
            Finset.min'_mem _ _
          generalize (Finset.univ.filter stop).min' hne = m at hm ⊢
          rw [hS] at hm
          obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hm
          rw [← hj']
          simp only [Fin.coe_succEmb, Fin.succ_le_succ_iff]
          exact Finset.min'_le _ _ hj
      rw [hmin]
      rfl
    · have hne : ¬ (Finset.univ.filter stop).Nonempty := by
        rw [hS]; simpa using hT
      rw [dif_neg hne, dif_neg hT]

private lemma l4_firstReward_zero (stop : Fin 0 → Prop) (x : Fin 0 → ℝ) :
    firstReward stop x = 0 := by
  classical
  unfold firstReward
  rw [dif_neg]
  simp

open Classical in
private lemma l4_ruleReward_succ (μ : Measure ℝ) {k : ℕ} (q x u : Fin (k + 1) → ℝ) :
    ruleReward μ q x u = if stopQ μ (q 0) (x 0) (u 0) then x 0
      else ruleReward μ (Fin.tail q) (Fin.tail x) (Fin.tail u) := by
  unfold ruleReward
  rw [l4_firstReward_succ]
  rfl

private lemma l4_tail_measurable (k : ℕ) :
    Measurable (fun x : Fin (k + 1) → ℝ => Fin.tail x) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

private lemma l4_ruleReward_measurable (μ : Measure ℝ) :
    ∀ {k : ℕ} (q : Fin k → ℝ),
      Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) => ruleReward μ q p.1 p.2)
  | 0, q => by
    have : (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) => ruleReward μ q p.1 p.2) = fun _ => 0 :=
      funext fun p => l4_firstReward_zero _ _
    rw [this]; exact measurable_const
  | k + 1, q => by
    classical
    have : (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) => ruleReward μ q p.1 p.2) =
        fun p => if stopQ μ (q 0) (p.1 0) (p.2 0) then p.1 0
          else ruleReward μ (Fin.tail q) (Fin.tail p.1) (Fin.tail p.2) :=
      funext fun p => l4_ruleReward_succ μ q p.1 p.2
    rw [this]
    have h0 : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) => (p.1 0, p.2 0)) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    have htail : Measurable
        (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) => (Fin.tail p.1, Fin.tail p.2)) :=
      ((l4_tail_measurable k).comp measurable_fst).prodMk
        ((l4_tail_measurable k).comp measurable_snd)
    exact Measurable.ite ((l4_measurableSet_stopQ μ (q 0)).preimage h0)
      ((measurable_pi_apply 0).comp measurable_fst)
      ((l4_ruleReward_measurable μ (Fin.tail q)).comp htail)

private lemma l4_pi_succ {k : ℕ} (M : Fin (k + 1) → Measure ℝ) [∀ i, SigmaFinite (M i)]
    (g : (Fin (k + 1) → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x, g x ∂Measure.pi M =
      ∫⁻ a, ∫⁻ y, g (Fin.cons a y) ∂Measure.pi (fun j : Fin k => M j.succ) ∂M 0 := by
  have hmp := (measurePreserving_piFinSuccAbove M 0).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [lintegral_prod (fun p => g ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p))
    (hg.comp (MeasurableEquiv.measurable _)).aemeasurable]
  have hcons : ∀ (a : ℝ) (y : Fin k → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (a, y) = Fin.cons a y := by
    intro a y
    ext i
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp_rw [hcons, Fin.succAbove_zero]

private instance l4_iid_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (SamuelCahnProphet.IID.iidLaw μ k) := by
  unfold SamuelCahnProphet.IID.iidLaw; infer_instance

private lemma l4_ruleValue_zero (μ : Measure ℝ) (q : Fin 0 → ℝ) : ruleValue μ q = 0 := by
  unfold ruleValue
  simp [ruleReward, l4_firstReward_zero]

private lemma l4_ruleValue_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    {k : ℕ} (q : Fin (k + 1) → ℝ) (hq : q 0 ∈ Ioc 0 1) :
    ruleValue μ q = Rq μ (q 0) + ENNReal.ofReal (1 - q 0) * ruleValue μ (Fin.tail q) := by
  have hS : MeasurableSet {p : ℝ × ℝ | stopQ μ (q 0) p.1 p.2} := l4_measurableSet_stopQ μ (q 0)
  have hf : Measurable (fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
      ENNReal.ofReal (ruleReward μ q p.1 p.2)) :=
    (l4_ruleReward_measurable μ q).ennreal_ofReal
  have hf' : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
      ENNReal.ofReal (ruleReward μ (Fin.tail q) p.1 p.2)) :=
    (l4_ruleReward_measurable μ (Fin.tail q)).ennreal_ofReal
  let G : (Fin k → ℝ) → ENNReal := fun y =>
    ∫⁻ v, ENNReal.ofReal (ruleReward μ (Fin.tail q) y v) ∂Measure.pi (fun _ : Fin k => unif01)
  have hG : Measurable G := hf'.lintegral_prod_right'
  have hVt : ruleValue μ (Fin.tail q) = ∫⁻ y, G y ∂Measure.pi (fun _ : Fin k => μ) := by
    unfold ruleValue SamuelCahnProphet.IID.iidLaw
    exact lintegral_prod _ hf'.aemeasurable
  let A : ℝ × ℝ → ENNReal :=
    Set.indicator {p : ℝ × ℝ | stopQ μ (q 0) p.1 p.2} (fun p => ENNReal.ofReal p.1)
  let B : ℝ × ℝ → ENNReal := Set.indicator {p : ℝ × ℝ | stopQ μ (q 0) p.1 p.2}ᶜ (fun _ => 1)
  have hA : Measurable A := measurable_fst.ennreal_ofReal.indicator hS
  have hB : Measurable B := measurable_const.indicator hS.compl
  have hf'y : ∀ y, Measurable (fun v => ENNReal.ofReal (ruleReward μ (Fin.tail q) y v)) :=
    fun y => by have h := hf'.comp (measurable_prodMk_left (x := y)); exact h
  have hAa : ∀ a, Measurable (fun b => A (a, b)) :=
    fun a => by have h := hA.comp (measurable_prodMk_left (x := a)); exact h
  have hBa : ∀ a, Measurable (fun b => B (a, b)) :=
    fun a => by have h := hB.comp (measurable_prodMk_left (x := a)); exact h
  have hpt : ∀ a y b v, ENNReal.ofReal (ruleReward μ q (Fin.cons a y) (Fin.cons b v)) =
      A (a, b) + B (a, b) * ENNReal.ofReal (ruleReward μ (Fin.tail q) y v) := by
    intro a y b v
    rw [l4_ruleReward_succ]
    simp only [Fin.cons_zero, Fin.tail_cons]
    by_cases h : stopQ μ (q 0) a b
    · have h1 : (a, b) ∈ {p : ℝ × ℝ | stopQ μ (q 0) p.1 p.2} := h
      simp [A, B, h, h1]
    · have h1 : (a, b) ∉ {p : ℝ × ℝ | stopQ μ (q 0) p.1 p.2} := h
      simp [A, B, h, h1]
  have hstep_u : ∀ a y,
      ∫⁻ u, ENNReal.ofReal (ruleReward μ q (Fin.cons a y) u)
        ∂Measure.pi (fun _ : Fin (k + 1) => unif01) =
      (∫⁻ b, A (a, b) ∂unif01) + (∫⁻ b, B (a, b) ∂unif01) * G y := by
    intro a y
    have hfu : Measurable (fun u => ENNReal.ofReal (ruleReward μ q (Fin.cons a y) u)) := by
      have h := hf.comp (measurable_prodMk_left (x := Fin.cons a y)); exact h
    rw [l4_pi_succ (fun _ => unif01) (fun u => ENNReal.ofReal (ruleReward μ q (Fin.cons a y) u)) hfu]
    have hinner : ∀ b,
        ∫⁻ v, ENNReal.ofReal (ruleReward μ q (Fin.cons a y) (Fin.cons b v))
          ∂Measure.pi (fun _ : Fin k => unif01) =
        A (a, b) + B (a, b) * G y := by
      intro b
      simp_rw [hpt a y b]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (hf'y y)]
    simp_rw [hinner]
    rw [lintegral_add_left (hAa a), lintegral_mul_const _ (hBa a)]
  have hstep_y : ∀ a,
      ∫⁻ y, ((∫⁻ b, A (a, b) ∂unif01) + (∫⁻ b, B (a, b) ∂unif01) * G y)
        ∂Measure.pi (fun _ : Fin k => μ) =
      (∫⁻ b, A (a, b) ∂unif01) + (∫⁻ b, B (a, b) ∂unif01) * ruleValue μ (Fin.tail q) := by
    intro a
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hG, hVt]
  have h0 : ruleValue μ q = ∫⁻ x, ∫⁻ u, ENNReal.ofReal (ruleReward μ q x u)
      ∂Measure.pi (fun _ : Fin (k + 1) => unif01) ∂Measure.pi (fun _ : Fin (k + 1) => μ) := by
    unfold ruleValue SamuelCahnProphet.IID.iidLaw
    exact lintegral_prod _ hf.aemeasurable
  rw [h0, l4_pi_succ (fun _ => μ) _ hf.lintegral_prod_right']
  simp_rw [hstep_u, hstep_y]
  rw [lintegral_add_left hA.lintegral_prod_right', lintegral_mul_const _ hB.lintegral_prod_right',
    ← lintegral_prod _ hA.aemeasurable, ← lintegral_prod _ hB.aemeasurable]
  have h1 : ∫⁻ p, A p ∂(μ.prod unif01) = Rq μ (q 0) := l4_stopQ_reward μ hμ hq
  have h2 : ∫⁻ p, B p ∂(μ.prod unif01) = ENNReal.ofReal (1 - q 0) := by
    simp only [B]
    rw [lintegral_indicator hS.compl, setLIntegral_const, one_mul,
      measure_compl hS (measure_ne_top _ _), measure_univ, l4_stopQ_measure μ hμ hq,
      ENNReal.ofReal_sub _ hq.1.le, ENNReal.ofReal_one]
  rw [h1, h2]

/-! ## The explicit formula `F` -/

private noncomputable def l4F (μ : Measure ℝ) : (k : ℕ) → (Fin k → ℝ) → ENNReal
  | 0, _ => 0
  | k + 1, q => Rq μ (q 0) + ENNReal.ofReal (1 - q 0) * l4F μ k (Fin.tail q)

private lemma l4_ruleValue_eq_F (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ {k : ℕ} (q : Fin k → ℝ), (∀ i, q i ∈ Ioc 0 1) → ruleValue μ q = l4F μ k q
  | 0, q, _ => by rw [l4_ruleValue_zero]; rfl
  | k + 1, q, hq => by
    rw [l4_ruleValue_succ μ hμ q (hq 0), l4_ruleValue_eq_F μ hμ (Fin.tail q) (fun i => hq i.succ)]
    rfl

private lemma l4_Rq_measurable (μ : Measure ℝ) : Measurable (Rq μ) :=
  (show Monotone (Rq μ) from fun _ _ hab => lintegral_mono_set (Ioc_subset_Ioc_right hab)).measurable

private lemma l4F_measurable (μ : Measure ℝ) : ∀ k, Measurable (l4F μ k)
  | 0 => measurable_const
  | k + 1 => by
    have : l4F μ (k + 1) = fun q => Rq μ (q 0) + ENNReal.ofReal (1 - q 0) * l4F μ k (Fin.tail q) :=
      funext fun _ => rfl
    rw [this]
    exact ((l4_Rq_measurable μ).comp (measurable_pi_apply 0)).add
      (((measurable_const.sub (measurable_pi_apply 0)).ennreal_ofReal).mul
        ((l4F_measurable μ k).comp (l4_tail_measurable k)))

/-! ## Step B: integrating `F` against a product law -/

private lemma l4_integral_F (μ : Measure ℝ) (k : ℕ) (L : ℕ → Measure ℝ)
    [∀ i, SigmaFinite (L i)] (hL : ∀ i < k, L i univ = 1) :
    ∫⁻ q, l4F μ k q ∂Measure.pi (fun j : Fin k => L j.val) =
      ∑ i ∈ Finset.range k, (∏ j ∈ Finset.range i, ∫⁻ x, ENNReal.ofReal (1 - x) ∂L j) *
        ∫⁻ x, Rq μ x ∂L i := by
  induction k generalizing L with
  | zero => simp [l4F]
  | succ k ih =>
    rw [l4_pi_succ (fun j : Fin (k + 1) => L j.val) _ (l4F_measurable μ (k + 1))]
    simp only [Fin.val_succ, Fin.val_zero]
    have hIH := ih (fun i => L (i + 1)) (fun i hi => hL (i + 1) (by omega))
    have huniv : Measure.pi (fun j : Fin k => L (j.val + 1)) univ = 1 := by
      rw [Measure.pi_univ]; exact Finset.prod_eq_one (fun j _ => hL _ (by omega))
    have hinner : ∀ a, ∫⁻ y, l4F μ (k + 1) (Fin.cons a y) ∂Measure.pi (fun j : Fin k => L (j.val + 1))
        = Rq μ a + ENNReal.ofReal (1 - a) *
          ∑ i ∈ Finset.range k, (∏ j ∈ Finset.range i, ∫⁻ x, ENNReal.ofReal (1 - x) ∂L (j + 1)) *
            ∫⁻ x, Rq μ x ∂L (i + 1) := by
      intro a
      have : ∀ y : Fin k → ℝ, l4F μ (k + 1) (Fin.cons a y) =
          Rq μ a + ENNReal.ofReal (1 - a) * l4F μ k y := fun y => by
        simp only [l4F, Fin.cons_zero, Fin.tail_cons]
      simp_rw [this]
      rw [lintegral_add_left measurable_const, lintegral_const, huniv, mul_one,
        lintegral_const_mul _ (l4F_measurable μ k), ← hIH]
    simp_rw [hinner]
    rw [lintegral_add_left (l4_Rq_measurable μ),
      lintegral_mul_const _ (show Measurable (fun x : ℝ => ENNReal.ofReal (1 - x)) from
        (measurable_const.sub measurable_id).ennreal_ofReal)]
    rw [Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, one_mul]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring


/-! ## Step C: the laws `qLaw` and the constants `rho` -/

private instance l4_qLaw_sf (n : ℕ) (ε : ℕ → ℝ) (i : ℕ) : SigmaFinite (qLaw n ε i) := by
  unfold qLaw; infer_instance

private lemma l4_psi_cont (n : ℕ) : Continuous (psi n) := by
  unfold psi; fun_prop

private lemma l4_psi_nonneg {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q ≤ 1) : 0 ≤ psi n q := by
  unfold psi
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)

private lemma l4_psi_pos {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q < 1) : 0 < psi n q := by
  unfold psi
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

private lemma l4_lintegral_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hnn' : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hnn x hx
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_Icc) hnn']

private lemma l4_eps_mono {n : ℕ} {ε : ℕ → ℝ} (hεmono : ∀ i < n, ε i < ε (i + 1)) :
    ∀ d i, i + d ≤ n → ε i ≤ ε (i + d)
  | 0, _, _ => le_rfl
  | d + 1, i, h => (l4_eps_mono hεmono d i (by omega)).trans ((hεmono (i + d) (by omega)).le)

private lemma l4_eps_bounds {n : ℕ} {ε : ℕ → ℝ} (hε0 : ε 0 = 0) (hεn : ε n = 1)
    (hεmono : ∀ i < n, ε i < ε (i + 1)) {i : ℕ} (hi : i ≤ n) : 0 ≤ ε i ∧ ε i ≤ 1 := by
  constructor
  · have h := l4_eps_mono hεmono i 0 (by omega)
    rw [zero_add, hε0] at h
    exact h
  · have h := l4_eps_mono hεmono (n - i) i (by omega)
    rw [Nat.add_sub_cancel' hi, hεn] at h
    exact h

private lemma l4_gam_succ (n : ℕ) (ε : ℕ → ℝ) (j : ℕ) :
    gam n ε (j + 1) = ∫ q in ε j..ε (j + 1), psi n q := by
  unfold gam
  rw [Nat.add_sub_cancel]

private lemma l4_qLaw_succ (n : ℕ) (ε : ℕ → ℝ) (j : ℕ) :
    qLaw n ε (j + 1) = (volume.restrict (Icc (ε j) (ε (j + 1)))).withDensity
      (fun q => ENNReal.ofReal (psi n q / gam n ε (j + 1))) := by
  unfold qLaw
  rw [Nat.add_sub_cancel]

private lemma l4_lintegral_qLaw (n : ℕ) (ε : ℕ → ℝ) (j : ℕ) (hγ : 0 ≤ gam n ε (j + 1))
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x, g x ∂qLaw n ε (j + 1) = ENNReal.ofReal (gam n ε (j + 1))⁻¹ *
      ∫⁻ x in Icc (ε j) (ε (j + 1)), ENNReal.ofReal (psi n x) * g x := by
  have hmeas : Measurable (fun q => ENNReal.ofReal (psi n q / gam n ε (j + 1))) :=
    ((l4_psi_cont n).measurable.div_const _).ennreal_ofReal
  have hmg : Measurable (fun x => ENNReal.ofReal (psi n x) * g x) :=
    (l4_psi_cont n).measurable.ennreal_ofReal.mul hg
  rw [l4_qLaw_succ, lintegral_withDensity_eq_lintegral_mul _ hmeas hg,
    ← lintegral_const_mul _ hmg]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hγ), mul_assoc]

private lemma l4_rho_succ (n : ℕ) (ε : ℕ → ℝ) : ∀ i, rho n ε (i + 1) =
    (∏ j ∈ Finset.range i, (gam n ε (j + 1))⁻¹ * ∫ q in ε j..ε (j + 1), psi n q * (1 - q)) *
      (gam n ε (i + 1))⁻¹
  | 0 => by simp [rho]
  | i + 1 => by
    show rho n ε (i + 2) = _
    rw [rho, l4_rho_succ n ε i, Finset.prod_range_succ]
    ring

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {n : ℕ} (hn : 2 ≤ n) (ε : ℕ → ℝ) (hε0 : ε 0 = 0) (hεn : ε n = 1)
    (hεmono : ∀ i < n, ε i < ε (i + 1)) :
    quantileValue μ n ε =
      ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (rho n ε i) *
        ∫⁻ q in Set.Icc (ε (i - 1)) (ε i), ENNReal.ofReal (psi n q) * Rq μ q := by
  have hb := fun {i : ℕ} (hi : i ≤ n) => l4_eps_bounds hε0 hεn hεmono hi
  have hγpos : ∀ j < n, 0 < gam n ε (j + 1) := by
    intro j hj
    rw [l4_gam_succ]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((l4_psi_cont n).intervalIntegrable _ _)
    · intro x hx
      exact l4_psi_pos hn (hx.2.trans_le (hb (show j + 1 ≤ n by omega)).2)
    · exact hεmono j hj
  have hprob : ∀ j < n, qLaw n ε (j + 1) univ = 1 := by
    intro j hj
    rw [← lintegral_one, l4_lintegral_qLaw n ε j (hγpos j hj).le _ measurable_const]
    simp only [mul_one]
    rw [l4_lintegral_Icc (hεmono j hj).le (l4_psi_cont n)
      (fun x hx => l4_psi_nonneg hn (hx.2.trans (hb (show j + 1 ≤ n by omega)).2)),
      ← l4_gam_succ, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hγpos j hj).le),
      inv_mul_cancel₀ (hγpos j hj).ne', ENNReal.ofReal_one]
  have hbj : ∀ j < n, ∫⁻ x, ENNReal.ofReal (1 - x) ∂qLaw n ε (j + 1) =
      ENNReal.ofReal ((gam n ε (j + 1))⁻¹ * ∫ q in ε j..ε (j + 1), psi n q * (1 - q)) := by
    intro j hj
    have hj1 : ε (j + 1) ≤ 1 := (hb (show j + 1 ≤ n by omega)).2
    have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (1 - x)) :=
      (measurable_const.sub measurable_id).ennreal_ofReal
    rw [l4_lintegral_qLaw n ε j (hγpos j hj).le _ hm1]
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun x => ENNReal.ofReal (psi n x * (1 - x)))
      (fun x hx => (ENNReal.ofReal_mul (l4_psi_nonneg hn (hx.2.trans hj1))).symm)]
    have hcont : Continuous (fun x : ℝ => psi n x * (1 - x)) :=
      (l4_psi_cont n).mul (continuous_const.sub continuous_id)
    rw [l4_lintegral_Icc (hεmono j hj).le hcont
      (fun x hx => mul_nonneg (l4_psi_nonneg hn (hx.2.trans hj1)) (by linarith [hx.2])),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hγpos j hj).le)]
  have hI : ∀ j < n, 0 ≤ ∫ q in ε j..ε (j + 1), psi n q * (1 - q) := by
    intro j hj
    have hj1 : ε (j + 1) ≤ 1 := (hb (show j + 1 ≤ n by omega)).2
    apply intervalIntegral.integral_nonneg (hεmono j hj).le
    intro x hx
    exact mul_nonneg (l4_psi_nonneg hn (hx.2.trans hj1)) (by linarith [hx.2])
  have hae : ∀ᵐ q ∂Measure.pi (fun j : Fin n => qLaw n ε (j.val + 1)), ∀ i, q i ∈ Ioc 0 1 := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ x ∂qLaw n ε (i.val + 1), x ∈ Ioc (0 : ℝ) 1 := by
      rw [l4_qLaw_succ]
      apply (withDensity_absolutelyContinuous _ _).ae_le
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with x hx hx0
      have h0 := (hb (show i.val ≤ n by omega)).1
      have h1 := (hb (show i.val + 1 ≤ n by omega)).2
      exact ⟨lt_of_le_of_ne (h0.trans hx.1) (Ne.symm hx0), hx.2.trans h1⟩
    exact Measure.tendsto_eval_ae_ae.eventually h1
  unfold quantileValue
  rw [lintegral_congr_ae (hae.mono fun q hq => l4_ruleValue_eq_F μ hμ q hq)]
  rw [l4_integral_F μ n (fun i => qLaw n ε (i + 1)) (fun i hi => hprob i hi)]
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
  rw [l4_lintegral_qLaw n ε i (hγpos i hi).le _ (l4_Rq_measurable μ), l4_rho_succ,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun j hj => mul_nonneg
      (inv_nonneg.mpr (hγpos j (by rw [Finset.mem_range] at hj; omega)).le)
      (hI j (by rw [Finset.mem_range] at hj; omega))),
    ENNReal.ofReal_prod_of_nonneg (fun j hj => mul_nonneg
      (inv_nonneg.mpr (hγpos j (by rw [Finset.mem_range] at hj; omega)).le)
      (hI j (by rw [Finset.mem_range] at hj; omega)))]
  rw [Finset.prod_congr rfl (fun j hj => hbj j (by rw [Finset.mem_range] at hj; omega))]
  ring
