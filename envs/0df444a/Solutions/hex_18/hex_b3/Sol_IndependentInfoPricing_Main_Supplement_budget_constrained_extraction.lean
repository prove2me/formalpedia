-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.budget_constrained_extraction
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:52.478887+00:00
-- url     : https://prove2.me/submissions/4bc84d9f-5005-47d8-88bc-718639896e90

import Definitions.hex_50.hex_8f.Def_IndependentInfoPricing_Main_Supplement_Orthant

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
open Topology Filter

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

private lemma half_survival (hD : RegularMagnitude D) {t : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ (scalarRevenue D).toReal) : 1 / 2 ≤ survival D t := by
  obtain ⟨f, hD, hreg⟩ := hD
  obtain ⟨q, hq, he, _⟩ := optimum hD
  rw [he, ENNReal.toReal_ofReal (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)] at htr
  obtain ⟨l, hl, hl0, _, hls⟩ := support_left hD
  rcases le_or_gt t l with h | h
  · linarith [tail_anti hD h]
  have ht0 := hl0.trans_lt h
  have hs : survival D q ≤ 1 := by have := hD.2.1.1; exact measureReal_le_one
  have htq : t ≤ q := htr.trans (mul_le_of_le_one_right hq hs)
  have hsq : 0 < survival D q := pos_of_mul_pos_right (ht0.trans_le htr) hq
  have hti := inside_tail hD hl h (hsq.trans_le (tail_anti hD htq))
  have hqi := inside_tail hD hl (h.trans_le htq) hsq
  have h1 := support_line hD hreg hti hl
  rw [hls, mul_one] at h1
  have h2 := support_line hD hreg hti (interior_subset hqi)
  unfold revenueCurve at htr
  by_contra! hlt
  rcases le_total 0 (reverseVirtual D f t) with hc | hc
  · have hct : reverseVirtual D f t < t := by
      nlinarith [mul_lt_mul_of_pos_left hlt (add_pos_of_pos_of_nonneg ht0 hc)]
    nlinarith [mul_nonneg hc hsq.le, mul_lt_mul_of_pos_left hlt (add_pos_of_pos_of_nonneg ht0 hc)]
  · nlinarith [mul_le_mul_of_nonpos_left (tail_anti hD htq) hc,
      mul_lt_mul_of_pos_left hlt ht0]

private lemma revenue_finite (hD : RegularMagnitude D) : scalarRevenue D ≠ ∞ := by
  obtain ⟨_, h, _⟩ := hD
  obtain ⟨_, _, hq, _⟩ := optimum h
  rw [hq]
  exact ENNReal.ofReal_ne_top

private lemma half_price (hD : RegularMagnitude D) {t : ℝ} (ht : 0 ≤ t)
    (htr : t ≤ (scalarRevenue D).toReal) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal t ≤ ENNReal.ofReal t * D (Set.Ici t) := by
  rw [mul_comm]
  apply mul_le_mul_right
  have h := ENNReal.ofReal_le_ofReal (half_survival hD ht htr)
  obtain ⟨_, hd, _⟩ := hD
  have := hd.2.1.1
  rw [survival, ENNReal.ofReal_toReal (measure_ne_top D _),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h ⊢
  exact h

private lemma allocate {ι : Type} (S : Finset ι) (W : ι → Measure ℝ)
    (hw : ∀ i ∈ S, RegularMagnitude (W i)) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ≥0∞) * min (∑ i ∈ S, scalarRevenue (W i)) (ENNReal.ofReal t) ≤
      ⨆ (p : ι → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i ∈ S, p i ≤ t),
        ∑ i ∈ S, ENNReal.ofReal (p i) * W i (Set.Ici (p i)) := by
  let r (i : ι) := (scalarRevenue (W i)).toReal
  let R := ∑ i ∈ S, r i
  have hr (i : ι) : 0 ≤ r i := ENNReal.toReal_nonneg
  have hn : 0 ≤ R := Finset.sum_nonneg fun i _ => hr i
  let u := min R t
  have hu : 0 ≤ u := le_min hn ht
  let a := u / R
  have ha : 0 ≤ a := div_nonneg hu hn
  have ha' : a ≤ 1 := by
    rcases hn.eq_or_lt with he | he
    · simp [a, ← he]
    · exact (div_le_one he).mpr (min_le_left _ _)
  let p (i : ι) := a * r i
  have hp (i : ι) : 0 ≤ p i := mul_nonneg ha (hr i)
  have hsum : ∑ i ∈ S, p i = u := by
    change ∑ i ∈ S, a * r i = u
    rw [← Finset.mul_sum]
    change u / R * R = u
    rcases hn.eq_or_lt with he | he
    · simp [u, ← he, ht]
    · exact div_mul_cancel₀ u he.ne'
  refine le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le (hsum.le.trans (min_le_right _ _)) ?_))
  have htotal : ENNReal.ofReal R = ∑ i ∈ S, scalarRevenue (W i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (s := S) (f := r) (fun i _ => hr i)]
    exact Finset.sum_congr rfl fun i hi => ENNReal.ofReal_toReal (revenue_finite (hw i hi))
  rw [← htotal, ← ENNReal.ofReal_min, ← show ∑ i ∈ S, p i = min R t from hsum,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => half_price (hw i hi) (hp i)
    (mul_le_of_le_one_left (hr i) ha')

theorem solution {Q : ℕ} (F : Marginals (Fin Q)) (S : Finset (Fin Q))
    (hF : RegularOrthant F S) (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ≥0∞) * min (aBar F S) (ENNReal.ofReal t) ≤ sepPlus F S t ∧
    (1 / 2 : ℝ≥0∞) * min (bBar F S) (ENNReal.ofReal t) ≤ sepMinus F S t := by
  constructor
  · exact allocate S (fun i => positiveBranch (F i)) hF.2.1 ht
  · exact allocate (Finset.univ \ S) (fun i => negativeBranch (F i))
      (fun i hi => hF.2.2 i (Finset.mem_sdiff.mp hi).2) ht
