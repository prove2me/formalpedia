-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.two_item_approximation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:56:28.575061+00:00
-- url     : https://prove2.me/submissions/c507cfe7-ddeb-4b6e-9d86-b028cbf6cd79

import Definitions.hex_90.hex_f6.Def_IndependentInfoPricing_Main_Supplement_TwoItem

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
open Filter Topology

variable {D : Measure ℝ} {f : ℝ → ℝ≥0∞}

private lemma support_eq (D : Measure ℝ) : lawSupport D = D.support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hsub
    exact (hx r hr).trans_le (measure_mono hsub)
  · intro hx r hr
    exact hx _ (Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r))

private lemma support_left (hD : MagnitudeScope D f) :
    ∃ l : ℝ, l ∈ lawSupport D ∧ 0 ≤ l ∧ (∀ x ∈ lawSupport D, l ≤ x) ∧ survival D l = 1 := by
  have := hD.2.1.1
  rw [support_eq]
  have hlo : (0 : ℝ) ∈ lowerBounds D.support := by
    intro x hx
    by_contra! h
    exact ((Measure.mem_support_iff_forall x).mp hx _ (Iio_mem_nhds h)).ne' hD.1
  have hne := Measure.nonempty_support (μ := D) (by intro h; simpa [h] using measure_univ (μ := D))
  have hb : BddBelow D.support := ⟨0, hlo⟩
  have hl := Measure.isClosed_support.csInf_mem hne hb
  refine ⟨_, hl, hlo hl, fun _ hx => csInf_le hb hx, ?_⟩
  have hp : D (Set.Ici (sInf D.support)) = 1 := by
    apply (prob_compl_eq_zero_iff measurableSet_Ici).mp
    exact measure_mono_null (Set.compl_subset_compl.mpr (fun _ hx => csInf_le hb hx))
      Measure.measure_compl_support
  rw [survival, hp, ENNReal.toReal_one]

private lemma inside_between (hD : MagnitudeScope D f) {x y z : ℝ}
    (hx : x ∈ lawSupport D) (hy : y ∈ lawSupport D) (hz : z ∈ Set.Ioo x y) :
    z ∈ interior (lawSupport D) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2)
    (hD.2.1.2.2.2.1.out hx hy))

private lemma inside_tail (hD : MagnitudeScope D f) {l x : ℝ} (hl : l ∈ lawSupport D)
    (hlx : l < x) (hx : 0 < survival D x) : x ∈ interior (lawSupport D) := by
  have : NullSingletonClass D := by rw [hD.2.1.2.2.1]; infer_instance
  have hp := (ENNReal.toReal_pos_iff.mp hx).1
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := D))] at hp
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ (Measure.measure_compl_support (μ := D))
  intro y hy hys
  rw [← support_eq] at hys
  exact hn (inside_between hD hl hys ⟨hlx, hy⟩)

private lemma tail_anti (hD : MagnitudeScope D f) : Antitone (survival D) := by
  have := hD.2.1.1
  exact fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr h)

private lemma survival_calculus (hD : MagnitudeScope D f) :
    Continuous (survival D) ∧ ∀ x ∈ interior (lawSupport D),
      HasDerivAt (survival D) (-(f x).toReal) x := by
  have := hD.2.1.1
  obtain ⟨_, hm, he, _, _, hc⟩ := hD.2.1
  let g := fun t => (f t).toReal
  have hfin : (∫⁻ x, f x) ≠ ∞ := by
    have h : D Set.univ = 1 := measure_univ
    rw [he, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at h
    exact h ▸ ENNReal.one_ne_top
  have hg : Integrable g := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have tail (x : ℝ) : survival D x = ∫ t in Set.Ioi x, g t := by
    rw [← integral_Ici_eq_integral_Ioi, survival, he, withDensity_apply f measurableSet_Ici]
    exact (integral_toReal hm.aemeasurable (ae_restrict_of_ae (ae_lt_top hm hfin))).symm
  have diff (a b : ℝ) (hab : a ≤ b) : survival D a = (∫ t in a..b, g t) + survival D b := by
    rw [tail, tail, intervalIntegral.integral_of_le hab, ← setIntegral_union _ measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hab]
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy
  have form : survival D = fun x => survival D 0 - ∫ t in (0 : ℝ)..x, g t := by
    funext x
    rcases le_total 0 x with h | h
    · linarith [diff 0 x h]
    · rw [intervalIntegral.integral_symm]
      linarith [diff x 0 h]
  rw [form]
  refine ⟨continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) _), ?_⟩
  intro x hx
  have hcx : ContinuousAt g x := hc.continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable
    hm.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hcx).const_sub _

private lemma revenue_enn (hD : MagnitudeScope D f) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (revenueCurve D p) = ENNReal.ofReal p * D (Set.Ici p) := by
  have := hD.2.1.1
  rw [revenueCurve, survival, ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (measure_ne_top D _)]

private lemma optimum (hD : MagnitudeScope D f) :
    ∃ q : ℝ, 0 ≤ q ∧ scalarRevenue D = ENNReal.ofReal (revenueCurve D q) ∧
      ∀ p : ℝ, 0 ≤ p → revenueCurve D p ≤ revenueCurve D q := by
  obtain ⟨q, hq, he⟩ := hD.2.2
  rw [← revenue_enn hD hq] at he
  refine ⟨q, hq, he, fun p hp => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)).mp
  rw [← he, revenue_enn hD hp]
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma adjusted_slope (hD : MagnitudeScope D f) {a b : ℝ}
    (ha : a ∈ lawSupport D) (hb : b ∈ lawSupport D) (hab : a < b) (c : ℝ) :
    ∃ z ∈ interior (lawSupport D), a < z ∧ z < b ∧
    (b + c) * survival D b - (a + c) * survival D a =
      (b - a) * (f z).toReal * (-virtualValue D f z - c) := by
  obtain ⟨hc, hd⟩ := survival_calculus hD
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => (x + c) * survival D x) (fun x => 1 * survival D x + (x+c) * (-(f x).toReal))
    hab ((continuous_id.add continuous_const).mul hc).continuousOn
    (fun x hx => ((hasDerivAt_id' x).add_const c).mul (hd x (inside_between hD ha hb hx)))
  have hi := inside_between hD ha hb hz
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨z, hi, hz.1, hz.2, ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, virtualValue]
  field_simp
  ring

private lemma support_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t p : ℝ} (ht : t ∈ interior (lawSupport D)) (hp : p ∈ lawSupport D) :
    (p + reverseVirtual D f t) * survival D p ≤ (t + reverseVirtual D f t) * survival D t := by
  rcases lt_trichotomy p t with h | rfl | h
  · obtain ⟨z, hz, _, hzt, he⟩ := adjusted_slope hD hp (interior_subset ht) h (reverseVirtual D f t)
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonneg.mpr (neg_le_neg (hreg hz ht hzt.le)))
  · exact le_rfl
  · obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset ht) hp h (reverseVirtual D f t)
    apply sub_nonpos.mp
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonpos.mpr (neg_le_neg (hreg ht hz htz.le)))

private lemma below_one (hD : MagnitudeScope D f) (x : ℝ) : survival D x ≤ 1 := by
  have := hD.2.1.1
  exact measureReal_le_one

private lemma good_sign (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t q : ℝ} (hti : t ∈ interior (lawSupport D)) (hqi : q ∈ lawSupport D)
    (htq : t < q) (hrev : revenueCurve D t ≤ revenueCurve D q) :
    0 ≤ reverseVirtual D f t := by
  obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset hti) hqi htq 0
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hz
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  simp only [add_zero, sub_zero] at he
  rw [reverseVirtual]
  apply le_trans _ (neg_le_neg (hreg hti hz htz.le))
  apply nonneg_of_mul_nonneg_right _ (mul_pos (sub_pos.mpr htq) hf)
  rw [← he]
  exact sub_nonneg.mpr hrev

private lemma global_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (hti : t ∈ interior (lawSupport D)) (ht : 0 ≤ t)
    (hc : 0 ≤ reverseVirtual D f t) {y : ℝ} (hy : 0 ≤ y) :
    (y + reverseVirtual D f t) * survival D y ≤ (t + reverseVirtual D f t) * survival D t := by
  obtain ⟨l, hl, _, _, hls⟩ := support_left hD
  rcases le_or_gt y l with h | h
  · apply le_trans _ (support_line hD hreg hti hl)
    rw [hls, mul_one]
    exact (mul_le_of_le_one_right (add_nonneg hy hc) (below_one hD y)).trans (by linarith)
  rcases (show 0 ≤ survival D y from ENNReal.toReal_nonneg).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact mul_nonneg (add_nonneg ht hc) ENNReal.toReal_nonneg
  exact support_line hD hreg hti (interior_subset (inside_tail hD hl h he))

private lemma has_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ p ∈ Set.Icc (0 : ℝ) t, ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D p + m * (y - t) := by
  obtain ⟨q, hq, _, hmax⟩ := optimum hD
  by_cases h : ∃ p ∈ Set.Icc (0 : ℝ) t, revenueCurve D q ≤ revenueCurve D p
  · obtain ⟨p, hp, hu⟩ := h
    refine ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, fun y hy => ?_⟩
    simpa using (hmax y hy).trans hu
  have htq : t < q := lt_of_not_ge fun e => h ⟨q, ⟨hq, e⟩, le_rfl⟩
  have hq0 : 0 < revenueCurve D q := by
    by_contra! he
    exact h ⟨0, ⟨le_rfl, ht⟩, by simpa [revenueCurve] using he⟩
  obtain ⟨l, hl, hl0, _, hls⟩ := support_left hD
  refine ⟨t, ⟨ht, le_rfl⟩, ?_⟩
  rcases le_or_gt t l with ht' | ht'
  · have ht1 : survival D t = 1 := le_antisymm (below_one hD t) (hls ▸ tail_anti hD ht')
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun y hy => ?_⟩
    rw [revenueCurve, revenueCurve, ht1]
    linarith [mul_le_of_le_one_right hy (below_one hD y)]
  have hsq : 0 < survival D q := pos_of_mul_pos_right hq0 hq
  have hti := inside_tail hD hl ht' (hsq.trans_le (tail_anti hD htq.le))
  have hqi := inside_tail hD hl (ht'.trans htq) hsq
  let c := reverseVirtual D f t
  have hc : 0 ≤ c := good_sign hD hreg hti (interior_subset hqi) htq (hmax t ht)
  have ht0 := hl0.trans_lt ht'
  have hs : 0 ≤ survival D t := ENNReal.toReal_nonneg
  have htc := add_pos_of_pos_of_nonneg ht0 hc
  refine ⟨c * survival D t / (t + c), ⟨by positivity, (div_le_one htc).mpr ?_⟩, ?_⟩
  · linarith [mul_le_of_le_one_right hc (below_one hD t)]
  intro y hy
  have line : (y + c) * survival D y ≤ (t + c) * survival D t := global_line hD hreg hti ht hc hy
  rw [revenueCurve, revenueCurve]
  field_simp
  by_cases hy0 : y = 0
  · subst y
    nlinarith [mul_nonneg (sq_nonneg t) hs]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hy (Ne.symm hy0)) hc)
  nlinarith only [mul_le_mul_of_nonneg_left line (mul_nonneg hy htc.le),
    mul_nonneg (mul_nonneg hc hs) (sq_nonneg (y - t))]

private lemma cap_bounds (hD : MagnitudeScope D f) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (revenueCurve D '' Set.Icc 0 t) := by
  refine ⟨t, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2

private lemma capped_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) : ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → cappedRevenue D y ≤ cappedRevenue D t + m * (y - t) := by
  obtain ⟨p, hp, m, hm, he⟩ := has_plane hD hreg ht
  have hpt : revenueCurve D p ≤ cappedRevenue D t := le_csSup (cap_bounds hD ht) ⟨p, hp, rfl⟩
  refine ⟨m, hm, fun y hy => csSup_le ⟨_, 0, ⟨le_rfl, hy⟩, rfl⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (he z hz.1).trans (add_le_add hpt (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hz.2 t) hm.1))

private lemma cap_compare (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s q d : ℝ} (hs : 0 < s) (hsq : s ≤ q) (hsup : s ∈ lawSupport D)
    (hq : 0 < survival D q) (hmax : ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q)
    (hd : 0 ≤ d) (hb : ∀ t ∈ Set.Ioo s q, reverseVirtual D f t ≤ s*d)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg' : ∀ x, s < x → g x = s * d * survival D x / x) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (cappedRevenue D y) ≤ ENNReal.ofReal (revenueCurve D s) +
      ∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y := by
  have hcont : Continuous (revenueCurve D) := continuous_id.mul (survival_calculus hD).1
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hy) hcont.continuousOn
  have hcap : cappedRevenue D y ≤ revenueCurve D p := by
    refine csSup_le ⟨_, p, hp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hpm hz
  rcases hsq.eq_or_lt with he | hlt
  · subst q
    exact le_add_right (ENNReal.ofReal_le_ofReal (hcap.trans (hmax p hp.1)))
  have hqi := inside_tail hD hsup hlt hq
  rcases le_or_gt p s with hps | hps
  · suffices h : revenueCurve D p ≤ revenueCurve D s from
      le_add_right (ENNReal.ofReal_le_ofReal (hcap.trans h))
    obtain ⟨l, hl, _, hlo, hls⟩ := support_left hD
    rcases (hlo s hsup).eq_or_lt with heq | hi
    · rw [revenueCurve, revenueCurve, ← heq, hls, mul_one]
      exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans (heq ▸ hps)
    have hsi := inside_tail hD hl hi (hq.trans_le (tail_anti hD hsq))
    have hc := good_sign hD hreg hsi (interior_subset hqi) hlt (hmax s hs.le)
    have hline := global_line hD hreg hsi hs.le hc hp.1
    unfold revenueCurve
    linarith [mul_le_mul_of_nonneg_left (tail_anti hD hps) hc]
  let z := min p q
  have hsz : s < z := lt_min hps hlt
  have hzq : z ≤ q := min_le_right _ _
  have hzy : z ≤ y := (min_le_left _ _).trans hp.2
  have hpz : revenueCurve D p ≤ revenueCurve D z := by
    rcases le_total p q with h | h
    · simp [z, min_eq_left h]
    · simpa [z, min_eq_right h] using hmax p hp.1
  have hcmp : revenueCurve D z ≤ revenueCurve D s + ∫ x in s..z, g x := by
    let G := fun u => ∫ x in s..u, g x
    have hG : Continuous G := intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) s
    have hder (x : ℝ) (hx : x ∈ Set.Ioo s z) : HasDerivAt (fun u => revenueCurve D u - G u)
        (1 * survival D x + x * (-(f x).toReal) - g x) x := by
      have hi := inside_between hD hsup (interior_subset hqi) (show x ∈ Set.Ioo s q from
        ⟨hx.1, hx.2.trans_le hzq⟩)
      exact ((hasDerivAt_id' x).mul ((survival_calculus hD).2 x hi)).sub
        (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s x)
          hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ _ hsz (hcont.sub hG).continuousOn hder
    have hxq := hx.2.trans_le hzq
    have hxi := inside_between hD hsup (interior_subset hqi) (show x ∈ Set.Ioo s q from ⟨hx.1,hxq⟩)
    have hx0 := hs.trans hx.1
    obtain ⟨hf, hfp⟩ := hD.2.1.2.2.2.2.1 x hxi
    have hfx := ENNReal.toReal_pos hfp.ne' hf
    have hc := good_sign hD hreg hxi (interior_subset hqi) hxq (hmax x hx0.le)
    have ident : survival D x - x * (f x).toReal = reverseVirtual D f x * (f x).toReal := by
      rw [reverseVirtual, virtualValue]
      field_simp
      ring
    have hle : survival D x - x * (f x).toReal ≤ g x := by
      rw [hg' x hx.1, ident]
      refine le_trans (mul_le_mul_of_nonneg_right (hb x ⟨hx.1, hxq⟩) hfx.le) ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hx0).mpr (by
        linarith [mul_nonneg hc hfx.le])) (mul_nonneg hs.le hd)
    have hdiff := (eq_div_iff (sub_pos.mpr hsz).ne').mp he
    simp only [Pi.sub_apply] at hdiff
    have hgs : G s = 0 := intervalIntegral.integral_same
    change revenueCurve D z ≤ revenueCurve D s + G z
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hsz.le)]
  refine le_trans (ENNReal.ofReal_le_ofReal (hcap.trans (hpz.trans hcmp))) ?_
  have hnn : 0 ≤ revenueCurve D s := mul_nonneg hs.le ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_add hnn (intervalIntegral.integral_nonneg hsz.le (fun x _ => hg0 x)),
    intervalIntegral.integral_of_le hsz.le, ofReal_integral_eq_lintegral_ofReal
      ((hg.intervalIntegrable s z).1) (Filter.Eventually.of_forall hg0)]
  apply add_le_add_right
  refine le_trans ?_ (lintegral_mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc s z ⊆ Set.Ioi s))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact le_of_eq (Set.indicator_of_mem (show y ∈ Set.Ici x from hx.2.trans hzy) (fun _ => ENNReal.ofReal (g x))).symm

private lemma integral_bound {E : Measure ℝ} [IsProbabilityMeasure D] [IsProbabilityMeasure E]
    {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) {R : ℝ≥0∞}
    (hr : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) ≤ R)
    {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ x, s < x → g x = s*d*survival D x / x) :
    (∫⁻ y, ∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y ∂volume ∂E) ≤
      R * ENNReal.ofReal d := by
  have hmeas : Measurable (Function.uncurry (fun y x : ℝ =>
      (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y)) := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ENNReal.ofReal (g p.2) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hg.measurable.comp measurable_snd).ennreal_ofReal measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hrpow : (∫⁻ x in Set.Ioi s, ENNReal.ofReal (x ^ (-2 : ℝ))) = ENNReal.ofReal (s⁻¹) := by
    have h2 : (-2 : ℝ) < -1 := by norm_num
    have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi s)] (fun x => x ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (hs.trans hx).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h2 hs) hn,
      integral_Ioi_rpow_of_lt h2 hs]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ ∫⁻ x in Set.Ioi s, (R * ENNReal.ofReal (s*d)) * ENNReal.ofReal (x ^ (-2 : ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 := hs.trans hx
      rw [lintegral_indicator_const measurableSet_Ici, hg' x hx]
      calc
        _ = (ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) * ENNReal.ofReal (s*d)) *
            ENNReal.ofReal (x ^ (-2 : ℝ)) := by
          have hId : s*d*survival D x / x = x * survival D x * (s*d) * x ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hx0.le, Real.rpow_two]
            field_simp
          have hnn : 0 ≤ survival D x := ENNReal.toReal_nonneg
          rw [hId, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hx0.le hnn)
            (mul_nonneg hs.le hd)), ENNReal.ofReal_mul (mul_nonneg hx0.le hnn),
            ENNReal.ofReal_mul hx0.le, survival, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          ac_rfl
        _ ≤ _ := by gcongr; exact hr x hx0.le
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), hrpow, mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hs.le hd), show s*d*s⁻¹ = d by field_simp]

private lemma median_price (hD : MagnitudeScope D f) : ∃ s : ℝ, 0 < s ∧ survival D s = 1/2 := by
  obtain ⟨l,hl,hl0,_,hls⟩ := support_left hD
  obtain ⟨q,hq,_,hm⟩ := optimum hD
  have hs : 0 < survival D 0 := by linarith [tail_anti hD hl0]
  have hn : 0 ≤ revenueCurve D q := mul_nonneg hq ENNReal.toReal_nonneg
  let x := 2 * revenueCurve D q + 1
  have hx : 0 < x := by unfold x; linarith
  have hx' : survival D x ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hx
    have h : x*survival D x ≤ revenueCurve D q := hm x hx.le
    linarith [show x=2*revenueCurve D q+1 from rfl]
  have h0 : 1/2 < survival D 0 := by linarith [tail_anti hD hl0]
  obtain ⟨s,hmem,he⟩ := intermediate_value_Icc' hx.le (survival_calculus hD).1.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (survival D x) (survival D 0) from ⟨hx',h0.le⟩)
  exact ⟨s,lt_of_le_of_ne hmem.1 (by intro e; subst s; linarith),he⟩

private lemma median_bound {E : Measure ℝ} {e : ℝ → ℝ≥0∞} (hD : MagnitudeScope D f)
    (hE : MagnitudeScope E e) (hreg : Regular D f) {R : ℝ≥0∞}
    (hr : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x * D (Set.Ici x) * E (Set.Ici x) ≤ R)
    {s : ℝ} (hs : 0 < s) (hd : survival D s = 1/2) (he : 1/2 ≤ survival E s) :
    relValue D E ≤ 3 * R := by
  have := hD.2.1.1
  have := hE.2.1.1
  have hb (p : ℝ) (hp : 0 ≤ p) (hps : p ≤ s) : ENNReal.ofReal (revenueCurve D p) ≤ 2 * R := by
    have h : (1/2:ℝ≥0∞) ≤ E (Set.Ici p) := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
      norm_num [ENNReal.toReal_div]
      exact he.trans (tail_anti hE hps)
    rw [revenue_enn hD hp,mul_comm 2,← ENNReal.div_le_iff (by norm_num) (by norm_num), div_eq_mul_inv,
      ← one_div]
    exact (mul_le_mul_right h _).trans (hr p hp)
  have hae : ∀ᵐ y ∂E, 0 ≤ y := by simpa [ae_iff,Set.Iio] using hE.1
  obtain ⟨q,hq,_,hmax⟩ := optimum hD
  rcases le_or_gt q s with h | h
  · apply le_trans (b := ENNReal.ofReal (revenueCurve D q))
    · apply lintegral_le_const
      filter_upwards [hae] with y hy
      apply ENNReal.ofReal_le_ofReal
      refine csSup_le ⟨_,0,⟨le_rfl,hy⟩,rfl⟩ ?_
      rintro _ ⟨z,hz,rfl⟩
      exact hmax z hz.1
    exact (hb _ hq h).trans (mul_le_mul_left (by norm_num) _)
  have hsq : 0 < survival D q := pos_of_mul_pos_right (show 0 < q * survival D q from
    (mul_pos hs (show 0 < survival D s by linarith)).trans_le (hmax s hs.le)) hq
  obtain ⟨l,hl,hl0,_,hls⟩ := support_left hD
  have hls' : l < s := lt_of_not_ge fun e => by linarith [tail_anti hD e]
  have hsi := inside_tail hD hl hls' (by linarith : 0 < survival D s)
  have hqi := inside_tail hD hl (hls'.trans h) hsq
  have hline := support_line hD hreg hsi hl
  rw [hls,hd] at hline
  have hvirt (x : ℝ) (hx : x ∈ Set.Ioo s q) : reverseVirtual D f x ≤ s*1 := by
    have hi := inside_between hD (interior_subset hsi) (interior_subset hqi) hx
    exact (neg_le_neg (hreg hsi hi hx.1.le)).trans (by change reverseVirtual D f s ≤ _; linarith)
  let g (x : ℝ) := s*1*survival D x / max x s
  have hg : Continuous g := (continuous_const.mul (survival_calculus hD).1).div
    (continuous_id.max continuous_const) (fun x => (hs.trans_le (le_max_right x s)).ne')
  have hg0 (x : ℝ) : 0 ≤ g x := div_nonneg (mul_nonneg (mul_nonneg hs.le zero_le_one) ENNReal.toReal_nonneg)
    (hs.le.trans (le_max_right x s))
  have hg' (x : ℝ) (hx : s < x) : g x = s*1*survival D x / x := by simp [g, max_eq_left hx.le]
  calc
    relValue D E ≤ ∫⁻ y, ENNReal.ofReal (revenueCurve D s) +
        (∫⁻ x in Set.Ioi s, (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y) ∂E :=
      lintegral_mono_ae (hae.mono fun _ hy => cap_compare hD hreg hs h.le
        (interior_subset hsi) hsq hmax zero_le_one hvirt hg hg0 hg' hy)
    _ ≤ 2 * R + R * ENNReal.ofReal 1 := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add (hb s hs.le le_rfl) (integral_bound hs zero_le_one hr hg hg')
    _ = _ := by rw [ENNReal.ofReal_one]; ring

private abbrev Grid := {q : ℚ // 0 ≤ q}

private def priceStep (p : ℝ → ℝ) (c : ℝ) (q : Grid) : ℝ → ℝ≥0∞ :=
  (Set.Ici ((q.val:ℝ)/c)).indicator (fun _ => ENNReal.ofReal (p q.val))

private def gridMax (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) (x : ℝ) : ℝ≥0∞ :=
  U.sup fun q => priceStep p c q x

private lemma grid_meas (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) : Measurable (gridMax p c U) := by
  induction U using Finset.induction_on with
  | empty => unfold gridMax; simp only [Finset.sup_empty]; exact measurable_const
  | @insert q U h ih =>
    have hm : Measurable (priceStep p c q) := measurable_const.indicator measurableSet_Ici
    unfold gridMax; simp only [Finset.sup_insert]
    exact hm.sup ih

private lemma cap_grid (D : Measure ℝ) (hn : ∀ᵐ x ∂D, 0 ≤ x)
    (a p : ℝ → ℝ) (ha : ∀ x : ℝ, 0 ≤ x → a x ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → p x ≤ x*a x)
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x*a y - p y ≤ x*a x - p x)
    {y : ℝ} (hy : 0 ≤ y) (hp : ∀ x : ℝ, 0 ≤ x → p x ∈ Set.Icc (0:ℝ) y)
    (hD : RegularMagnitude D) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ENNReal.ofReal (cappedRevenue D y) := by
  obtain ⟨f,hD,hreg⟩ := hD
  obtain ⟨b,hb,plane⟩ := capped_plane hD hreg hy
  let K := cappedRevenue D y - b*y
  have supp (r : ℝ) (hr : 0 ≤ r) : revenueCurve D r ≤ K + b*r := by
    have hcap : revenueCurve D r ≤ cappedRevenue D r := le_csSup (cap_bounds hD hr) ⟨r,⟨hr,le_rfl⟩,rfl⟩
    unfold K; linarith [plane r hr]
  have hk : 0 ≤ K := by simpa [revenueCurve] using supp 0 le_rfl
  have hb0 := hb.1
  have hmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : a x ≤ a y ∧ p x ≤ p y := by
    have h1 := hic x hx y (hx.trans h)
    have h2 := hic y (hx.trans h) x hx
    have he : a x ≤ a y := by
      rcases h.eq_or_lt with rfl | ht
      · exact le_rfl
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht); linarith
    exact ⟨he, by linarith [mul_le_mul_of_nonneg_left he hx]⟩
  have aux (c : ℝ) (hc : 1 < c) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤
      ENNReal.ofReal (c*K+b*y) := by
    have hc0 : 0 < c := by linarith
    have nonneg (q : Grid) : (0:ℝ) ≤ q.val := by exact_mod_cast q.property
    have bound (U : Finset Grid) (A P : ℝ) (hA : 0 ≤ A) (hP : 0 ≤ P)
        (hu : ∀ q ∈ U, a q.val ≤ A ∧ p q.val ≤ P) :
        (∫⁻ x, gridMax p c U x ∂D) ≤ ENNReal.ofReal (c*K*A+b*P) := by
      induction U using Finset.induction_on_max generalizing A P with
      | empty => simp [gridMax]
      | insert u U hlt ih =>
        have hu0 := nonneg u
        have pre : ∃ z w : ℝ, 0 ≤ z ∧ 0 ≤ w ∧ z ≤ a u.val ∧ w ≤ p u.val ∧
            (∀ q ∈ U, a q.val ≤ z ∧ p q.val ≤ w) ∧
            p u.val - w ≤ (u.val:ℝ) * (a u.val - z) ∧
            ∀ x ∈ Set.Ici ((u.val:ℝ)/c), ENNReal.ofReal w ≤ gridMax p c U x := by
          by_cases he : U.Nonempty
          · obtain ⟨q,hq,hqmax⟩ := U.exists_max_image (fun q => (q.val:ℝ)) he
            have hqu : (q.val:ℝ) ≤ u.val := by exact_mod_cast (hlt q hq : q.val < u.val).le
            have h := hmono (nonneg q) hqu
            refine ⟨a q.val,p q.val,(ha _ (nonneg q)).1,(hp _ (nonneg q)).1,h.1,h.2,
              fun r hr => hmono (nonneg r) (hqmax r hr), by linarith [hic _ hu0 _ (nonneg q)],?_⟩
            intro x hx
            apply le_trans _ (Finset.le_sup (f := fun i => priceStep p c i x) hq)
            rw [priceStep,Set.indicator_of_mem (show x ∈ Set.Ici ((q.val:ℝ)/c) from
              (div_le_div_of_nonneg_right hqu hc0.le).trans hx)]
          · rw [Finset.not_nonempty_iff_eq_empty.mp he]
            exact ⟨0,0,le_rfl,le_rfl,(ha _ hu0).1,(hp _ hu0).1,by simp,by simpa using hir _ hu0,by simp⟩
        obtain ⟨z,w,hz,hw,hz',hw',hprev,hd,hold⟩ := pre
        let δ := p u.val - w
        let d := a u.val - z
        have hδ : 0 ≤ δ := sub_nonneg.mpr hw'
        have hd0 : 0 ≤ d := sub_nonneg.mpr hz'
        let r := δ / (c*d)
        have hr : 0 ≤ r := div_nonneg hδ (mul_nonneg hc0.le hd0)
        have hrl : r ≤ (u.val:ℝ)/c ∧ δ = c*d*r := by
          rcases hd0.eq_or_lt with h | h
          · have he : δ = 0 := by change δ ≤ (u.val:ℝ)*d at hd; rw [← h,mul_zero] at hd; exact le_antisymm hd hδ
            simp [r,he,div_nonneg hu0 hc0.le]
          · refine ⟨(div_le_div_iff₀ (by positivity : 0 < c*d) hc0).mpr ?_,by unfold r; field_simp⟩
            change δ ≤ (u.val:ℝ)*d at hd
            linarith [mul_le_mul_of_nonneg_left hd hc0.le]
        have hstep : (∫⁻ x, gridMax p c (insert u U) x ∂D) ≤
            ∫⁻ x, gridMax p c U x + (Set.Ici r).indicator (fun _ => ENNReal.ofReal δ) x ∂D := by
          apply lintegral_mono
          intro x
          simp only [gridMax,Finset.sup_insert]
          refine sup_le ?_ (le_add_right le_rfl)
          by_cases hx : x ∈ Set.Ici ((u.val:ℝ)/c)
          · rw [priceStep,Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ Set.Ici r from hrl.1.trans hx)]
            refine le_trans ?_ (add_le_add (hold x hx) le_rfl)
            rw [← ENNReal.ofReal_add hw hδ,show w+δ = p u.val by unfold δ; ring]
          · rw [priceStep,Set.indicator_of_notMem hx]; exact bot_le
        rw [lintegral_add_left (grid_meas p c U),lintegral_indicator_const measurableSet_Ici] at hstep
        have hi : ENNReal.ofReal δ * D (Set.Ici r) ≤ ENNReal.ofReal (c*K*d+b*δ) := by
          have := hD.2.1.1
          rw [← ENNReal.ofReal_toReal (measure_ne_top D (Set.Ici r)), ← ENNReal.ofReal_mul hδ]
          apply ENNReal.ofReal_le_ofReal
          rw [hrl.2,← survival]
          have h := supp r hr
          unfold revenueCurve at h
          linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc0.le hd0)]
        refine hstep.trans ((add_le_add (ih z w hz hw hprev) hi).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨h1,h2⟩ := hu u (Finset.mem_insert_self _ _)
        unfold d δ
        linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0.le hk),mul_le_mul_of_nonneg_left h2 hb0]
    have hdom : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ∫⁻ x, ⨆ U : Finset Grid, gridMax p c U x ∂D := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      rcases hx.eq_or_lt with h | h
      · subst x
        rw [ENNReal.ofReal_of_nonpos (by simpa using hir 0 le_rfl)]; exact bot_le
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x*c by nlinarith)
      let t : Grid := ⟨q, by exact_mod_cast (h.trans hq).le⟩
      refine le_iSup_of_le ({t} : Finset Grid) ?_
      rw [gridMax,Finset.sup_singleton,priceStep,Set.indicator_of_mem
        (show x ∈ Set.Ici ((t.val:ℝ)/c) from (div_le_iff₀ hc0).mpr hq'.le)]
      exact ENNReal.ofReal_le_ofReal (hmono h.le hq.le).2
    have hdir : Directed (· ≤ ·) (gridMax p c) := fun U V => ⟨U ∪ V,
      fun x => Finset.sup_mono Finset.subset_union_left,fun x => Finset.sup_mono Finset.subset_union_right⟩
    rw [lintegral_iSup_directed (fun U => (grid_meas p c U).aemeasurable) hdir] at hdom
    exact hdom.trans (iSup_le fun U => by
      simpa using bound U 1 y zero_le_one hy (fun q _ => ⟨(ha _ (nonneg q)).2,(hp _ (nonneg q)).2⟩))
  have hcont : Continuous (fun c => ENNReal.ofReal (c*K+b*y)) :=
    ENNReal.continuous_ofReal.comp (show Continuous (fun c => c*K+b*y) by fun_prop)
  have hlim := (hcont.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  rw [one_mul,show K+b*y = cappedRevenue D y by unfold K; ring] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact aux c hc

private lemma info_le {ι : Type} [Fintype ι] (F : Measure (Values ι)) : opt F ≤ optRel F := by
  classical
  refine iSup_le fun m => iSup_le fun hm => ?_
  have ha : Measurable m.allocation := hm.1.1.comp
    (measurable_id.subtype_mk (h := fun _ => Set.mem_univ _))
  let X (v : Values ι) := if dot v (1-m.allocation v) ≤ dot v (m.allocation v)
      then m.allocation v else 1-m.allocation v
  let Y (v : Values ι) : Values ι := if 0 ≤ ∑ i,v i then 1 else 0
  let A (v : Values ι) := if dot v (Y v) ≤ dot v (X v) then X v else Y v
  have hx : Measurable X := by
    unfold X dot
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ha (measurable_const.sub ha)
  have hy : Measurable Y := by
    unfold Y
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const
  have hmA : Measurable A := by
    unfold A dot
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) hx hy
  have he (v : Values ι) : dot v (A v) = binaryValue v (m.allocation v) := by
    have heX : dot v (X v) = max (dot v (m.allocation v)) (dot v (1-m.allocation v)) := by
      unfold X; split_ifs with h
      · exact (max_eq_left h).symm
      exact (max_eq_right (le_of_not_ge h)).symm
    have heY : dot v (Y v) = max (∑ i,v i) 0 := by
      unfold Y; split_ifs with h
      · rw [max_eq_left h]; simp [dot]
      rw [max_eq_right (le_of_not_ge h)]; simp [dot]
    rw [binaryValue,← heX,← heY]
    unfold A; split_ifs with h
    · exact (max_eq_left h).symm
    exact (max_eq_right (le_of_not_ge h)).symm
  have hle (v w : Values ι) : dot v (A w) ≤ binaryValue v (m.allocation w) := by
    unfold A X Y binaryValue
    split_ifs <;> simp [dot] <;> grind
  let d : DirectMechanism ι := ⟨A,m.price⟩
  have hd : RelaxedOn Set.univ d := by
    refine ⟨⟨hmA.comp measurable_subtype_coe,hm.1.2.1,?_⟩,?_,?_⟩
    · intro v hv
      refine ⟨(hm.1.2.2 v hv).1,fun i => ?_⟩
      have hk := (hm.1.2.2 v hv).2 i
      change A v i ∈ _
      unfold A X Y
      split_ifs <;> simp [Set.mem_Icc] at hk ⊢ <;> constructor <;> linarith [hk.1,hk.2]
    · intro v hv w hw
      change dot v (A w) - m.price w ≤ dot v (A v) - m.price v
      rw [he]
      exact (sub_le_sub_right (hle v w) _).trans (hm.2.2 v hv w hw)
    · intro v hv
      change _ ≤ dot v (A v) - m.price v
      rw [he]; exact hm.2.1 v hv
  exact le_iSup_of_le d (le_iSup_of_le hd le_rfl)

private def vec (x y : ℝ) : Values (Fin 2) := fun i => if i = 0 then x else -y

private lemma vec_meas : Measurable (fun u : ℝ × ℝ => vec u.1 u.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i <;> simp [vec] <;> fun_prop

private lemma law_vec (X Y : Measure ℝ) [IsProbabilityMeasure X] [IsProbabilityMeasure Y] :
    twoItemLaw X Y = Measure.map (fun u : ℝ × ℝ => vec u.1 u.2) (X.prod Y) := by
  have : ∀ i, IsProbabilityMeasure (oppositeLaw X Y i) := by
    intro i
    unfold oppositeLaw; split; infer_instance; exact Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.pi_eq
  intro A hA
  have he : (fun u : ℝ × ℝ => vec u.1 u.2) ⁻¹' Set.univ.pi A =
      (A 0) ×ˢ ((fun y : ℝ => -y) ⁻¹' A 1) := by
    ext; simp [Set.mem_pi,Fin.forall_fin_two,vec]
  rw [Measure.map_apply vec_meas (MeasurableSet.pi (Set.to_countable _) (fun i _ => hA i)),
    he,Measure.prod_prod,Fin.prod_univ_two]
  simp only [oppositeLaw,show (1:Fin 2) ≠ 0 by decide,↓reduceIte]
  rw [Measure.map_apply (by fun_prop) (hA 1)]

private lemma plus_slice (X : Measure ℝ) (hx : RegularMagnitude X)
    (hX : ∀ᵐ x ∂X, 0 ≤ x) (m : DirectMechanism (Fin 2)) (y : ℝ) (hy : 0 ≤ y)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ m.price (vec x y) ∧ ∀ i, m.allocation (vec x y) i ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → outside (vec x y) ≤ dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y))
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ z : ℝ, 0 ≤ z → dot (vec x y) (m.allocation (vec z y)) - m.price (vec z y) ≤
      dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y)) :
    (∫⁻ x, ENNReal.ofReal (m.price (vec x y)) ∂X) ≤ ENNReal.ofReal (cappedRevenue X y) := by
  let a (x : ℝ) := m.allocation (vec x y) 0
  let p (x : ℝ) := m.price (vec x y) + y*m.allocation (vec x y) 1
  have hle (x : ℝ) (h : 0 ≤ x) : m.price (vec x y) ≤ p x := le_add_of_nonneg_right
    (mul_nonneg hy ((hp x h).2 1).1)
  have hd (x z : ℝ) : dot (vec x y) (m.allocation (vec z y)) - m.price (vec z y) = x*a z - p z := by
    simp [dot,Fin.sum_univ_two,a,p,vec]; ring
  have h0 (x : ℝ) (h : 0 ≤ x) : 0 ≤ x*a x - p x ∧ x-y ≤ x*a x - p x := by
    have hi := hir x h
    rw [hd, outside,Fin.sum_univ_two] at hi
    simpa only [vec,↓reduceIte,show (1:Fin 2) ≠ 0 by decide, max_le_iff,sub_eq_add_neg] using hi
  apply le_trans (b:=∫⁻ x, ENNReal.ofReal (p x) ∂X)
  · exact lintegral_mono_ae (hX.mono fun x h => ENNReal.ofReal_le_ofReal (hle x h))
  refine cap_grid X hX a p (fun x h => (hp x h).2 0) (fun x h => sub_nonneg.mp (h0 x h).1)
    ?_ hy ?_ hx
  · intro x h z hz
    simpa only [hd] using hic x h z hz
  intro x h
  refine ⟨(hp _ h).1.trans (hle x h), ?_⟩
  have ha : a x ≤ 1 := ((hp x h).2 0).2
  linarith [(h0 x h).2, mul_le_of_le_one_right h ha]

private lemma minus_slice (Y : Measure ℝ) (hy : RegularMagnitude Y)
    (hY : ∀ᵐ y ∂Y, 0 ≤ y) (m : DirectMechanism (Fin 2)) (x : ℝ) (hx : 0 ≤ x)
    (hp : ∀ y : ℝ, 0 ≤ y → 0 ≤ m.price (vec x y) ∧ ∀ i, m.allocation (vec x y) i ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ y : ℝ, 0 ≤ y → outside (vec x y) ≤ dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y))
    (hic : ∀ y : ℝ, 0 ≤ y → ∀ z : ℝ, 0 ≤ z → dot (vec x y) (m.allocation (vec x z)) - m.price (vec x z) ≤
      dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y)) :
    (∫⁻ y, ENNReal.ofReal (m.price (vec x y)) ∂Y) ≤ ENNReal.ofReal (cappedRevenue Y x) := by
  let a (y : ℝ) := 1-m.allocation (vec x y) 1
  let p (y : ℝ) := m.price (vec x y) + x*(1-m.allocation (vec x y) 0)
  have ha (y : ℝ) (h : 0 ≤ y) : a y ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ((hp y h).2 1).2,
    sub_le_self _ ((hp y h).2 1).1⟩
  have hle (y : ℝ) (h : 0 ≤ y) : m.price (vec x y) ≤ p y := le_add_of_nonneg_right
    (mul_nonneg hx (sub_nonneg.mpr ((hp y h).2 0).2))
  have hd (y z : ℝ) : dot (vec x y) (m.allocation (vec x z)) - m.price (vec x z) = y*a z - p z + (x-y) := by
    simp [dot,Fin.sum_univ_two,a,p,vec]; ring
  have h0 (y : ℝ) (h : 0 ≤ y) : 0 ≤ y*a y - p y ∧ y-x ≤ y*a y - p y := by
    have hi := hir y h
    rw [hd, outside,Fin.sum_univ_two] at hi
    simp only [vec,↓reduceIte,show (1:Fin 2) ≠ 0 by decide, max_le_iff] at hi
    constructor <;> linarith [hi.1,hi.2]
  apply le_trans (b:=∫⁻ y, ENNReal.ofReal (p y) ∂Y)
  · exact lintegral_mono_ae (hY.mono fun y h => ENNReal.ofReal_le_ofReal (hle y h))
  refine cap_grid Y hY a p ha (fun y h => sub_nonneg.mp (h0 y h).1) ?_ hx ?_ hy
  · intro y h z hz
    have hu := hic y h z hz
    rw [hd,hd] at hu
    linarith
  intro y h
  exact ⟨(hp _ h).1.trans (hle y h), by linarith [(h0 y h).2,mul_le_of_le_one_right h (ha y h).2]⟩

private lemma rel_slices (X Y : Measure ℝ) (hX : RegularMagnitude X) (hY : RegularMagnitude Y) :
    optRelOn quadrant (twoItemLaw X Y) ≤ min (relValue X Y) (relValue Y X) := by
  obtain ⟨fx,hx,hrx⟩ := hX
  obtain ⟨fy,hy,hry⟩ := hY
  have := hx.2.1.1
  have := hy.2.1.1
  have hae : ∀ᵐ x ∂X, 0 ≤ x := by simpa [ae_iff,Set.Iio] using hx.1
  have hbe : ∀ᵐ y ∂Y, 0 ≤ y := by simpa [ae_iff,Set.Iio] using hy.1
  let e : (ℝ × ℝ) ≃ᵐ Values (Fin 2) := {
    toFun := fun p => vec p.1 p.2
    invFun := fun v => (v 0,-v 1)
    left_inv := by intro p; simp [vec]
    right_inv := by intro v; funext i; fin_cases i <;> simp [vec]
    measurable_toFun := vec_meas
    measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1).neg }
  have mp : MeasurePreserving e (X.prod Y) (twoItemLaw X Y) := ⟨vec_meas,(law_vec _ _).symm⟩
  have swap : MeasurePreserving Prod.swap (Y.prod X) (X.prod Y) := Measure.measurePreserving_swap
  have hq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : vec x y ∈ quadrant := by simp [quadrant,vec,hx,hy]
  refine iSup_le fun m => iSup_le fun hm => ?_
  rw [revenue,← mp.lintegral_comp_emb e.measurableEmbedding]
  apply le_min
  · rw [← swap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
    apply le_trans (lintegral_prod_le _)
    apply lintegral_mono_ae
    filter_upwards [hbe] with y h
    exact plus_slice X ⟨_,hx,hrx⟩ hae m y h (fun x h' => hm.1.2.2 _ (hq _ _ h' h))
      (fun x h' => hm.2.2 _ (hq _ _ h' h)) (fun x h' z hz => hm.2.1 _ (hq _ _ h' h) _ (hq _ _ hz h))
  apply le_trans (lintegral_prod_le _)
  apply lintegral_mono_ae
  filter_upwards [hae] with x h
  exact minus_slice Y ⟨_,hy,hry⟩ hbe m x h (fun y h' => hm.1.2.2 _ (hq _ _ h h'))
    (fun y h' => hm.2.2 _ (hq _ _ h h')) (fun y h' z hz => hm.2.1 _ (hq _ _ h h') _ (hq _ _ h hz))

theorem solution (X Y : Measure ℝ)
    (hX : RegularMagnitude X) (hY : RegularMagnitude Y) :
    opt (twoItemLaw X Y) ≤ 3 * scalarRevenue (minLaw X Y) ∧
    scalarRevenue (minLaw X Y) = fullRev (twoItemLaw X Y) := by
  have hrel := rel_slices X Y hX hY
  obtain ⟨fx,hx,hrx⟩ := hX
  obtain ⟨fy,hy,hry⟩ := hY
  have := hx.2.1.1
  have := hy.2.1.1
  have hmin (p : ℝ) : minLaw X Y (Set.Ici p) = X (Set.Ici p) * Y (Set.Ici p) := by
    rw [minLaw, Measure.map_apply (by fun_prop) measurableSet_Ici,
      show (fun q : ℝ × ℝ => min q.1 q.2) ⁻¹' Set.Ici p = Set.Ici p ×ˢ Set.Ici p by
        ext q; change p ≤ min q.1 q.2 ↔ p ≤ q.1 ∧ p ≤ q.2; simp, Measure.prod_prod]
  have hr (p : ℝ) (hp : 0 ≤ p) : ENNReal.ofReal p * X (Set.Ici p) * Y (Set.Ici p) ≤
      scalarRevenue (minLaw X Y) := by
    refine le_iSup_of_le p (le_iSup_of_le hp ?_)
    rw [hmin,mul_assoc]
  constructor
  · have hu : optRel (twoItemLaw X Y) ≤ optRelOn quadrant (twoItemLaw X Y) := by
      refine iSup_le fun m => iSup_le fun hm => ?_
      have em : Measurable (fun x : quadrant => (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set (Values (Fin 2))))) :=
        measurable_subtype_coe.subtype_mk
      have h : RelaxedOn quadrant m := ⟨⟨hm.1.1.comp em,hm.1.2.1.comp em,
        fun v _ => hm.1.2.2 v (Set.mem_univ _)⟩,fun v _ w _ => hm.2.1 v (Set.mem_univ _) w (Set.mem_univ _),
        fun v _ => hm.2.2 v (Set.mem_univ _)⟩
      exact le_iSup_of_le m (le_iSup_of_le h le_rfl)
    apply le_trans (((info_le _).trans hu).trans hrel)
    obtain ⟨s,hs,hS⟩ := median_price hx
    obtain ⟨t,ht,hT⟩ := median_price hy
    rcases le_total s t with h | h
    · exact min_le_of_left_le (median_bound hx hy hrx hr hs hS (hT.ge.trans (tail_anti hy h)))
    exact min_le_of_right_le (median_bound hy hx hry (fun p hp => by rw [mul_right_comm]; exact hr p hp)
      ht hT (hS.ge.trans (tail_anti hx h)))
  · rw [scalarRevenue, fullRev]
    refine iSup_congr fun p => iSup_congr fun hp => ?_
    rw [law_vec, Measure.map_apply vec_meas (by unfold positiveTotal negativeTotal; measurability),
      minLaw, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    apply measure_congr
    have hae : ∀ᵐ x ∂X, 0 ≤ x := by simpa [ae_iff,Set.Iio] using hx.1
    have hbe : ∀ᵐ y ∂Y, 0 ≤ y := by simpa [ae_iff,Set.Iio] using hy.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,Measure.quasiMeasurePreserving_snd.ae hbe] with q hq hq'
    apply propext
    change p ≤ min q.1 q.2 ↔ p ≤ positiveTotal (vec q.1 q.2) ∧ p ≤ negativeTotal (vec q.1 q.2)
    simp only [positiveTotal,negativeTotal,vec,Fin.sum_univ_two,show (1:Fin 2) ≠ 0 by decide,
      ↓reduceIte,neg_neg,max_eq_left hq,max_eq_left hq',max_eq_right (neg_nonpos.mpr hq),
      max_eq_right (neg_nonpos.mpr hq'),add_zero,zero_add]
    simp
