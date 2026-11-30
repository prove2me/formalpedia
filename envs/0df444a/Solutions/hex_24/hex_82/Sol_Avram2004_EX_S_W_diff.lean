-- Prove2me | solution 1 for Avram2004.EX.S_W_diff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:12.972482+00:00
-- url     : https://prove2.me/submissions/8dfcd23e-48be-4f27-84ab-7e38df40c0e3

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_b5.hex_f6.Thm_Avram2004_EX_S_Tminus_isStoppingTime
import Theorems.hex_cf.hex_a2.Thm_Avram2004_EX_S_Tminus_le
import Theorems.hex_69.hex_b5.Thm_Avram2004_EX_S_Tplus_creep
import Theorems.hex_a7.hex_04.Thm_Avram2004_EX_S_gap_BV
import Theorems.hex_3a.hex_4a.Thm_Avram2004_EX_S_two_sided_up

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.SHAPE

open Avram2004.Markov92562e40 Avram2004.EX

theorem S_W_mono_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Monotone (WW P X q) := by
  show Monotone (Shared.W P X 0 q)
  rw [W_eq_Wq 𝓕 P X hX hq]
  intro x y hxy
  by_cases hx : x ≤ 0
  · have h0 : Wq P X q x = 0 := by unfold Wq; rw [if_pos hx]
    rw [h0]; exact Wq_nonneg 𝓕 P X hX hq y
  · have hy : ¬ y ≤ 0 := fun h => hx (hxy.trans h)
    have hκ := kap_pos 𝓕 P X hX hq
    unfold Wq
    rw [if_neg hx, if_neg hy]
    have h1 : (Gq P X q x).toReal ≤ (Gq P X q y).toReal :=
      ENNReal.toReal_mono (Gq_ne_top 𝓕 P X hX hq y) (Gq_mono P X q hxy)
    have h2 : Real.exp (kap P X q * x) ≤ Real.exp (kap P X q * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hκ.le)
    have h3 : 0 ≤ (Gq P X q x).toReal := ENNReal.toReal_nonneg
    apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hκ.le) h1 h3 (by positivity)

theorem Gq_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) : Gq P X q x ≠ 0 := by
  have hXL := hX.isSNLevy
  have := nuq_finite hq
  have hY := measurable_Ynr hXL
  intro hz
  have hS : MeasurableSet {z : ℝ × Ω | -Ynr X z ≤ x} := measurableSet_le hY.neg measurable_const
  have hm : Measurable (fun z => if -Ynr X z ≤ x then
      ENNReal.ofReal (Real.exp (kap P X q * Ynr X z)) else (0 : ℝ≥0∞)) :=
    Measurable.ite hS
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hY)))
      measurable_const
  unfold Gq at hz
  have hae := (lintegral_eq_zero_iff hm).mp hz
  have hS0 : ((nuq q).prod P) {z : ℝ × Ω | -Ynr X z ≤ x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with z hz'
    intro hzS
    have : -Ynr X z ≤ x := hzS
    simp only [Pi.zero_apply] at hz'
    rw [if_pos this] at hz'
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hz'
  rw [Measure.prod_apply_symm hS] at hS0
  have hae2 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).mp hS0
  obtain ⟨ω, hω⟩ := hae2.exists
  simp only [Pi.zero_apply] at hω

  have hrc : Tendsto (fun r => X r ω) (𝓝[Ici 0] 0) (𝓝 0) := by
    have := hXL.right_continuous ω 0
    rwa [ContinuousWithinAt, hXL.start_zero ω] at this
  have hev : ∀ᶠ r in 𝓝[Ici (0 : ℝ≥0)] (0 : ℝ≥0), X r ω ∈ Ioo (-(x / 2)) (x / 2) :=
    hrc (Ioo_mem_nhds (by linarith) (by linarith))
  have hI : Ici (0 : ℝ≥0) = univ := by ext; simp
  rw [hI, nhdsWithin_univ] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Ioo (0 : ℝ) ε ⊆ (fun s => (s, ω)) ⁻¹' {z : ℝ × Ω | -Ynr X z ≤ x} := by
    intro s hs
    simp only [mem_preimage, Set.mem_ofPred_eq]
    have hball' : ∀ u : ℝ≥0, u ≤ Real.toNNReal s → X u ω ∈ Ioo (-(x / 2)) (x / 2) := by
      intro u hu
      apply hball
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg u)]
      have : (u : ℝ) ≤ s := by
        have := NNReal.coe_le_coe.mpr hu
        rwa [Real.coe_toNNReal _ hs.1.le] at this
      linarith [hs.2]
    have hsup : sSup ((fun u => X u ω) '' Iic (Real.toNNReal s)) ≤ x / 2 := by
      apply csSup_le (Set.image_nonempty.mpr nonempty_Iic)
      rintro _ ⟨u, hu, rfl⟩
      exact (hball' u hu).2.le
    have hl := (hball' (Real.toNNReal s) le_rfl).1
    unfold Ynr
    simp only
    linarith
  have hpos : (nuq q) (Ioo 0 ε) ≠ 0 := by
    rw [nuq, Ne, withDensity_apply_eq_zero' (by fun_prop)]
    have : {s : ℝ | ENNReal.ofReal (Real.exp (-(q * s))) ≠ 0} = univ := by
      ext s; simp [Real.exp_pos]
    rw [this, univ_inter, Measure.restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioi, max_self, Real.volume_Ioo]
    simp [hε]
  exact hpos (measure_mono_null hsub hω)

theorem S_W_pos_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) : 0 < WW P X q x := by
  show 0 < Shared.W P X 0 q x
  rw [W_eq_Wq 𝓕 P X hX hq]
  have hκ := kap_pos 𝓕 P X hX hq
  unfold Wq
  rw [if_neg (not_le.mpr hx)]
  have : 0 < (Gq P X q x).toReal :=
    ENNReal.toReal_pos (Gq_pos 𝓕 P X hX hq hx) (Gq_ne_top 𝓕 P X hX hq x)
  positivity

theorem interp_of_incr {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hinc : ∀ x y h : ℝ, 0 < x → x ≤ y → 0 < h → f (y + h) - f y ≤ f (x + h) - f x)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * f x + t * f y ≤ f (x + t * (y - x)) := by
  set φ : ℝ → ℝ := fun t => f (x + t * (y - x)) - ((1 - t) * f x + t * f y) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := by
    apply ContinuousOn.sub
    · refine hc.comp (by fun_prop : Continuous fun t : ℝ => x + t * (y - x)).continuousOn ?_
      intro t ht
      simp only [mem_Ioi]
      nlinarith [ht.1]
    · fun_prop
  by_contra hneg
  have hlt : φ t < 0 := by simp only [hφ]; linarith
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hφc
  have hmin' := isMinOn_iff.mp hmin
  set mv := φ tm with hmv
  have hmneg : mv < 0 := lt_of_le_of_lt (hmin' t ht) hlt
  set M := Icc (0 : ℝ) 1 ∩ φ ⁻¹' {mv} with hM
  have hMc : IsClosed M := hφc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hMne : M.Nonempty := ⟨tm, htm, rfl⟩
  have hMb : BddBelow M := ⟨0, fun t ht => ht.1.1⟩
  have ht0 := hMc.csInf_mem hMne hMb
  set t0 := sInf M with ht0def
  have hφ0 : φ 0 = 0 := by simp only [hφ]; ring_nf
  have hφ1 : φ 1 = 0 := by simp only [hφ]; ring_nf
  have ht0eq : φ t0 = mv := ht0.2
  have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1.1 (fun h => by rw [← h] at ht0eq; linarith)
  have ht0lt : t0 < 1 := lt_of_le_of_ne ht0.1.2 (fun h => by rw [h] at ht0eq; linarith)
  set h := min t0 (1 - t0) with hhdef
  have hh : 0 < h := lt_min ht0pos (by linarith)
  have hh1 : h ≤ t0 := min_le_left _ _
  have hh2 : h ≤ 1 - t0 := min_le_right _ _
  have hA : mv < φ (t0 - h) := by
    have hge : mv ≤ φ (t0 - h) := hmin' _ ⟨by linarith, by linarith⟩
    rcases hge.lt_or_eq with hlt' | heq
    · exact hlt'
    · exfalso
      have hmem : t0 - h ∈ M := ⟨⟨by linarith, by linarith⟩, heq.symm⟩
      have := csInf_le hMb hmem
      linarith
  have hB : mv ≤ φ (t0 + h) := hmin' _ ⟨by linarith, by linarith⟩
  have hyx : 0 < y - x := by linarith
  have hI := hinc (x + (t0 - h) * (y - x)) (x + t0 * (y - x)) (h * (y - x))
    (by nlinarith) (by nlinarith) (by positivity)
  have e1 : x + (t0 - h) * (y - x) + h * (y - x) = x + t0 * (y - x) := by ring
  have e2 : x + t0 * (y - x) + h * (y - x) = x + (t0 + h) * (y - x) := by ring
  rw [e1, e2] at hI
  rw [← ht0eq] at hA hB
  simp only [hφ] at hA hB
  nlinarith

theorem concave_of_incr {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hinc : ∀ x y h : ℝ, 0 < x → x ≤ y → 0 < h → f (y + h) - f y ≤ f (x + h) - f x) :
    ConcaveOn ℝ (Ioi 0) f := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro a ha b hb s t hs ht hst
  simp only [smul_eq_mul]
  rcases lt_trichotomy a b with hab | rfl | hab
  · have := interp_of_incr hc hinc ha hab ⟨ht, by linarith⟩
    have e : s = 1 - t := by linarith
    subst e
    have e2 : (1 - t) * a + t * b = a + t * (b - a) := by ring
    rw [e2]; exact this
  · have e : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
    rw [e, ← add_mul, hst, one_mul]
  · have := interp_of_incr hc hinc hb hab ⟨hs, by linarith⟩
    have e : t = 1 - s := by linarith
    subst e
    have e2 : s * a + (1 - s) * b = b + s * (a - b) := by ring
    rw [e2]; linarith

theorem discount_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  cases T with
  | top => exact le_rfl
  | coe t => exact (Real.exp_pos _).le

theorem Tminus_anti {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    Exit.Tminus x₀ X b ω ≤ Exit.Tminus x₀ X a ω := by
  unfold Exit.Tminus
  exact biInf_mono fun t ht => ⟨ht.1, ht.2.trans hab⟩

theorem Tplus_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    Exit.Tplus x₀ X a ω ≤ Exit.Tplus x₀ X b ω := by
  unfold Exit.Tplus
  exact biInf_mono fun t ht => ⟨ht.1, hab.trans ht.2⟩

theorem up_ratio {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun ω => if Exit.Tplus 0 X h ω < Exit.Tminus 0 X (-x) ω
      then Exit.discount q (Exit.Tplus 0 X h ω) else 0) P ∧
    ∫ ω, (if Exit.Tplus 0 X h ω < Exit.Tminus 0 X (-x) ω
      then Exit.discount q (Exit.Tplus 0 X h ω) else 0) ∂P = WW P X q x / WW P X q (x + h) := by
  obtain ⟨i1, e1⟩ := S_two_sided_up 𝓕 P X hX (a := -x) (b := h) (x := 0) hq (by linarith) hh
  have r1 : (0 : ℝ) - -x = x := by ring
  have r2 : h - -x = x + h := by ring
  rw [r1, r2] at e1
  exact ⟨i1, e1⟩

theorem ratio_mono {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x y h : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 0 < h) :
    WW P X q x / WW P X q (x + h) ≤ WW P X q y / WW P X q (y + h) := by
  obtain ⟨i1, e1⟩ := up_ratio 𝓕 P X hX hq hx hh
  obtain ⟨i2, e2⟩ := up_ratio 𝓕 P X hX hq (lt_of_lt_of_le hx hxy) hh
  rw [← e1, ← e2]
  refine integral_mono i1 i2 (fun ω => ?_)
  have hT := Tminus_anti X 0 (neg_le_neg hxy) ω
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hT) h2
  · exact discount_nonneg _ _
  · exact le_rfl

theorem WW_continuousOn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : ContinuousOn (WW P X q) (Ioi 0) := by
  show ContinuousOn (Shared.W P X 0 q) _
  rw [W_eq_Wq 𝓕 P X hX hq]
  exact Wq_continuousOn 𝓕 P X hX hq (hat 𝓕 P X hX hq)

theorem S_W_logconcave_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (WW P X q x)) := by
  have hpos : ∀ x, 0 < x → 0 < WW P X q x := fun x hx => S_W_pos_pf 𝓕 P X hX hq hx
  apply concave_of_incr
  · exact (WW_continuousOn 𝓕 P X hX hq).log fun x hx => (hpos x hx).ne'
  · intro x y h hx hxy hh
    have hr := ratio_mono 𝓕 P X hX hq hx hxy hh
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have hl := Real.log_le_log (div_pos (hpos x hx) (hpos _ (by linarith))) hr
    rw [Real.log_div (hpos x hx).ne' (hpos _ (by linarith)).ne',
      Real.log_div (hpos y hy).ne' (hpos _ (by linarith)).ne'] at hl
    linarith

theorem diff_of_gap {W : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hpos : ∀ x, 0 < x → 0 < W x)
    (hmono : Monotone W) (hcv : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x))) (g : ℝ → ℝ)
    (hg : ∀ ε, 0 < ε → ε < k → g ε = W k / W (k + ε) - W (k - ε) / W k)
    (hlim : Tendsto (fun ε => g ε / ε) (𝓝[>] 0) (𝓝 0)) : DifferentiableAt ℝ W k := by
  set f : ℝ → ℝ := fun x => -Real.log (W x) with hfdef
  have hf : ConvexOn ℝ (Ioi 0) f := hcv.neg
  have hki : k ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk
  set L := derivWithin f (Iio k) k with hLdef
  set R := derivWithin f (Ioi k) k with hRdef
  have hLR : L ≤ R := hf.leftDeriv_le_rightDeriv_of_mem_interior hki
  have hWk := hpos k hk
  set c := W (k / 2) / W k with hcdef
  have hc : 0 < c := div_pos (hpos _ (by linarith)) hWk
  have hbound : ∀ ε, 0 < ε → ε ≤ k / 2 → c * (R - L) ≤ g ε / ε := by
    intro ε hε hεk
    have hb := hf.rightDeriv_le_slope_of_mem_interior hki (show k + ε ∈ Ioi 0 by
      simp only [mem_Ioi]; linarith) (by linarith : k < k + ε)
    have ha := hf.slope_le_leftDeriv_of_mem_interior (show k - ε ∈ Ioi 0 by
      simp only [mem_Ioi]; linarith) hki (by linarith : k - ε < k)
    rw [slope_def_field, show k + ε - k = ε by ring] at hb
    rw [slope_def_field, show k - (k - ε) = ε by ring] at ha
    set a := f k - f (k - ε) with hadef
    set b := f (k + ε) - f k with hbdef
    have hb' : ε * R ≤ b := by rw [le_div_iff₀ hε] at hb; linarith
    have ha' : a ≤ ε * L := by rw [div_le_iff₀ hε] at ha; linarith
    have hpk1 := hpos (k + ε) (by linarith)
    have hpk2 := hpos (k - ε) (by linarith)
    have e1 : W k / W (k + ε) = Real.exp b := by
      rw [hbdef, hfdef]
      simp only
      rw [show -Real.log (W (k + ε)) - -Real.log (W k) = Real.log (W k) - Real.log (W (k + ε)) by
        ring, Real.exp_sub, Real.exp_log hWk, Real.exp_log hpk1]
    have e2 : W (k - ε) / W k = Real.exp a := by
      rw [hadef, hfdef]
      simp only
      rw [show -Real.log (W k) - -Real.log (W (k - ε)) = Real.log (W (k - ε)) - Real.log (W k) by
        ring, Real.exp_sub, Real.exp_log hWk, Real.exp_log hpk2]
    have hge : c ≤ Real.exp a := by
      rw [← e2, hcdef]
      exact div_le_div_of_nonneg_right (hmono (by linarith)) hWk.le
    have hexp : Real.exp a * (b - a) ≤ Real.exp b - Real.exp a := by
      have h1 := Real.add_one_le_exp (b - a)
      have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
        rw [← Real.exp_add]; ring_nf
      rw [h2]
      have := Real.exp_pos a
      nlinarith
    have hba : ε * (R - L) ≤ b - a := by nlinarith
    have hRL0 : 0 ≤ R - L := by linarith
    have hgε : g ε = Real.exp b - Real.exp a := by rw [hg ε hε (by linarith), e1, e2]
    rw [le_div_iff₀ hε, hgε]
    have h3 : c * (ε * (R - L)) ≤ Real.exp a * (b - a) := by
      apply mul_le_mul hge hba (by positivity) (Real.exp_pos a).le
    nlinarith
  have hRL : R ≤ L := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * (R - L) ≤ g ε / ε := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < k / 2 by linarith)] with ε hε
      exact hbound ε hε.1 hε.2.le
    have := ge_of_tendsto hlim hev
    by_contra hcon
    push Not at hcon
    have : 0 < c * (R - L) := mul_pos hc (by linarith)
    linarith
  have hR := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hki
  have hL := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hki
  have hEq : L = R := le_antisymm hLR hRL
  have hfd : HasDerivAt f L k := by
    have h1 := hL.Iic_of_Iio
    have h2 : HasDerivWithinAt f L (Ici k) k := by rw [hEq]; exact hR.Ici_of_Ioi
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  have hev : W =ᶠ[𝓝 k] fun x => Real.exp (-f x) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx
    simp only [hfdef, neg_neg]
    rw [Real.exp_log (hpos x hx)]
  exact (hfd.differentiableAt.neg.exp).congr_of_eventuallyEq hev

theorem gapD_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {q k ε : ℝ} (hε : 0 < ε) (hεk : ε < k) (ω : Ω) :
    gapD X q k ε ω =
      (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-k) ω then Exit.discount q (Exit.Tplus 0 X ε ω)
        else 0) -
      (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-(k - ε)) ω then
        Exit.discount q (Exit.Tplus 0 X ε ω) else 0) := by
  rw [show -(k - ε) = ε - k by ring]
  unfold gapD
  have hAC : Exit.Tminus 0 X (ε - k) ω ≤ Exit.Tminus 0 X (-k) ω :=
    Tminus_anti X 0 (by linarith) ω
  rcases lt_trichotomy (Exit.Tminus 0 X (ε - k) ω) (Exit.Tplus 0 X ε ω) with h | h | h
  · rw [if_neg (not_lt.mpr h.le), sub_zero]
    by_cases hBC : Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-k) ω
    · rw [if_pos ⟨h, hBC⟩, if_pos hBC]
    · rw [if_neg (fun hh => hBC hh.2), if_neg hBC]
  · rw [if_neg (fun hh : _ ∧ _ => absurd hh.1 (by rw [h]; exact lt_irrefl _)),
      if_neg (show ¬ (Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (ε - k) ω) from by
        rw [h]; exact lt_irrefl _), sub_zero]
    cases hB : Exit.Tplus 0 X ε ω with
    | top => simp
    | coe t =>
      exfalso
      have h1 := S_Tplus_creep hX hε ω t hB
      have h2 := S_Tminus_le hX 0 (ε - k) ω t (h.trans hB)
      linarith
  · rw [if_neg (fun hh => (lt_asymm h hh.1)), if_pos (lt_of_lt_of_le h hAC), if_pos h, sub_self]

theorem Tplus_le_of {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {x c : ℝ} {ω : Ω} (t : ℝ≥0) (ht : 0 < t)
    (h : c ≤ x + X t ω) : Exit.Tplus x X c ω ≤ t := by
  unfold Exit.Tplus; exact iInf₂_le t ⟨ht, h⟩

theorem Tminus_le_of {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {x c : ℝ} {ω : Ω} (t : ℝ≥0) (ht : 0 < t)
    (h : x + X t ω ≤ c) : Exit.Tminus x X c ω ≤ t := by
  unfold Exit.Tminus; exact iInf₂_le t ⟨ht, h⟩

theorem le_Tminus_of {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {x c : ℝ} {ω : Ω} {b : ℝ≥0}
    (h : ∀ t : ℝ≥0, 0 < t → x + X t ω ≤ c → b ≤ t) : (b : WithTop ℝ≥0) ≤ Exit.Tminus x X c ω := by
  unfold Exit.Tminus; exact le_iInf₂ fun t ht => WithTop.coe_le_coe.2 (h t ht.1 ht.2)

theorem rc_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (ω : Ω) (t : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ v : ℝ≥0, t ≤ v → (v : ℝ) < t + δ → |X v ω - X t ω| < θ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hX.right_continuous ω t) θ hθ
  refine ⟨δ, hδ, fun v htv hv => ?_⟩
  have hd : dist v t < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (by simpa using htv)]; linarith
  have := h htv hd
  rwa [Real.dist_eq] at this

open Classical in

noncomputable def Gfun (q k ε : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ r : ℚ, if (0 < r ∧ k / 2 < w (Real.toNNReal r) ∧
      ∀ r' : ℚ, 0 < r' → r' ≤ r → -ε ≤ w (Real.toNNReal r'))
    then ENNReal.ofReal (Real.exp (-(q * r))) else 0

theorem measurable_Gfun (q k ε : ℝ) : Measurable (Gfun q k ε) := by
  unfold Gfun
  refine Measurable.iSup fun r => Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.and measurable_const (Measurable.and ?_
    (Measurable.forall fun r' => Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_pi_apply _))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_pi_apply _))

theorem Gfun_le_fresh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k) (hε : 0 < ε) (ω : Ω) :
    Gfun q k ε (fun u => X u ω) ≤ ENNReal.ofReal
      (if Exit.Tplus 0 X (k / 2) ω < Exit.Tminus 0 X (-(2 * ε)) ω
        then Exit.discount q (Exit.Tplus 0 X (k / 2) ω) else 0) := by
  unfold Gfun
  refine iSup_le fun r => ?_
  by_cases hr : (0 < r ∧ k / 2 < X (Real.toNNReal r) ω ∧
      ∀ r' : ℚ, 0 < r' → r' ≤ r → -ε ≤ X (Real.toNNReal r') ω)
  swap
  · rw [if_neg hr]; exact bot_le
  rw [if_pos hr]
  obtain ⟨hr0, hrk, hrall⟩ := hr
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set t := Real.toNNReal r with htdef
  have htr : (t : ℝ) = r := Real.coe_toNNReal _ hr0'.le
  have ht0 : 0 < t := by rw [← NNReal.coe_pos, htr]; exact hr0'
  have hT1 : Exit.Tplus 0 X (k / 2) ω ≤ t := Tplus_le_of t ht0 (by rw [zero_add]; linarith)

  have hXt : 0 < X t ω := by linarith
  obtain ⟨δ0, hδ0, hball0⟩ := rc_ball hX ω t hXt
  set b := Real.toNNReal (r + δ0 / 2) with hbdef
  have hbr : (b : ℝ) = r + δ0 / 2 := Real.coe_toNNReal _ (by linarith)
  have hb : (b : WithTop ℝ≥0) ≤ Exit.Tminus 0 X (-(2 * ε)) ω := by
    refine le_Tminus_of fun u hu0 hu => ?_
    rw [zero_add] at hu
    by_contra hlt
    push Not at hlt
    have hlt' : (u : ℝ) < r + δ0 / 2 := by rw [← hbr]; exact_mod_cast hlt
    rcases le_or_gt t u with htu | hut
    · have := hball0 u htu (by rw [htr]; linarith)
      have := (abs_lt.mp this).1
      linarith
    · obtain ⟨δu, hδu, hballu⟩ := rc_ball hX ω u hε
      have hut' : (u : ℝ) < r := by rw [← htr]; exact_mod_cast hut
      obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn (lt_min hut' (by linarith : (u : ℝ) < u + δu))
      have hr'pos : (0 : ℝ) < r' := lt_of_le_of_lt u.2 hr'1
      have hv : ((Real.toNNReal r' : ℝ≥0) : ℝ) = r' := Real.coe_toNNReal _ hr'pos.le
      have hle := hrall r' (by exact_mod_cast hr'pos)
        (by have := (lt_min_iff.mp hr'2).1; exact_mod_cast this.le)
      have hu1 : u ≤ Real.toNNReal r' := by
        rw [← NNReal.coe_le_coe, hv]; exact hr'1.le
      have := hballu (Real.toNNReal r') hu1 (by rw [hv]; exact (lt_min_iff.mp hr'2).2)
      have := (abs_lt.mp this).2
      linarith
  have htb : t < b := by rw [← NNReal.coe_lt_coe, hbr, htr]; linarith
  have hlt : Exit.Tplus 0 X (k / 2) ω < Exit.Tminus 0 X (-(2 * ε)) ω :=
    lt_of_le_of_lt hT1 (lt_of_lt_of_le (WithTop.coe_lt_coe.2 htb) hb)
  rw [if_pos hlt]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hT1)
  rw [← hs] at hT1 ⊢
  have hst : (s : ℝ) ≤ r := by rw [← htr]; exact_mod_cast WithTop.coe_le_coe.mp hT1
  show ENNReal.ofReal (Real.exp (-(q * r))) ≤ ENNReal.ofReal (Real.exp (-q * s))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith

theorem gap_le_F {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {q k ε : ℝ} (hq : 0 < q) (_hk : 0 < k) (hε : 0 < ε) (hεk : ε < k)
    (ω : Ω) (h1 : Exit.Tminus 0 X (ε - k) ω < Exit.Tplus 0 X ε ω)
    (h2 : Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-k) ω) :
    ENNReal.ofReal (Exit.discount q (Exit.Tplus 0 X ε ω)) ≤
      ENNReal.ofReal (Real.exp (-(q * (finT (Exit.Tminus 0 X (ε - k)) ω : ℝ)))) *
        Gfun q k ε (postPath X (finT (Exit.Tminus 0 X (ε - k)) ω) ω) := by
  obtain ⟨s1, hs1⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h2)
  obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h1)
  have hfin : finT (Exit.Tminus 0 X (ε - k)) ω = t0 := by unfold finT; rw [← ht0]; rfl
  rw [hfin, ← hs1]
  have hts : t0 < s1 := by rw [← ht0, ← hs1] at h1; exact WithTop.coe_lt_coe.mp h1
  have hY : X t0 ω ≤ ε - k := by have := S_Tminus_le hX 0 (ε - k) ω t0 ht0.symm; linarith
  have hXs1 : X s1 ω = ε := by have := S_Tplus_creep hX hε ω s1 hs1.symm; linarith
  have hbefore : ∀ v : ℝ≥0, 0 < v → v < s1 → -k < X v ω := by
    intro v hv hvs
    by_contra hcon
    push Not at hcon
    have hC := Tminus_le_of (x := 0) (c := -k) (X := X) (ω := ω) v hv (by rw [zero_add]; exact hcon)
    have : (v : WithTop ℝ≥0) < Exit.Tminus 0 X (-k) ω :=
      lt_trans (by rw [← hs1]; exact WithTop.coe_lt_coe.2 hvs) h2
    exact absurd (lt_of_lt_of_le this hC) (lt_irrefl _)
  set Y := X t0 ω with hYdef
  set S : ℝ := (s1 : ℝ) - t0 with hSdef
  have hS : 0 < S := by have := NNReal.coe_lt_coe.2 hts; linarith
  have hθ : 0 < ε - Y - k / 2 := by linarith
  obtain ⟨δ, hδ, hball⟩ := rc_ball hX ω s1 hθ
  have key : ∀ η, 0 < η → η < δ →
      ENNReal.ofReal (Real.exp (-(q * (S + η)))) ≤ Gfun q k ε (postPath X t0 ω) := by
    intro η hη hηδ
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show S < S + η by linarith)
    have hρpos : (0 : ℝ) < ρ := hS.trans hρ1
    unfold Gfun
    refine le_iSup_of_le ρ ?_
    have hcond : (0 < ρ ∧ k / 2 < postPath X t0 ω (Real.toNNReal ρ) ∧
        ∀ r' : ℚ, 0 < r' → r' ≤ ρ → -ε ≤ postPath X t0 ω (Real.toNNReal r')) := by
      refine ⟨by exact_mod_cast hρpos, ?_, ?_⟩
      · unfold postPath
        have hv : ((t0 + Real.toNNReal ρ : ℝ≥0) : ℝ) = t0 + ρ := by
          rw [NNReal.coe_add, Real.coe_toNNReal _ hρpos.le]
        have hsv : s1 ≤ t0 + Real.toNNReal ρ := by
          rw [← NNReal.coe_le_coe, hv]; linarith
        have := hball _ hsv (by rw [hv]; linarith)
        rw [hXs1] at this
        have := (abs_lt.mp this).1
        linarith
      · intro r' hr'0 hr'ρ
        have hr'pos : (0 : ℝ) < r' := by exact_mod_cast hr'0
        have hr'le : (r' : ℝ) ≤ ρ := by exact_mod_cast hr'ρ
        unfold postPath
        have hv : ((t0 + Real.toNNReal r' : ℝ≥0) : ℝ) = t0 + r' := by
          rw [NNReal.coe_add, Real.coe_toNNReal _ hr'pos.le]
        rcases lt_or_ge (t0 + Real.toNNReal r') s1 with hvs | hsv
        · have hvpos : 0 < t0 + Real.toNNReal r' := by
            rw [← NNReal.coe_pos, hv]; have := t0.2; linarith
          have := hbefore _ hvpos hvs
          linarith
        · have := hball _ hsv (by rw [hv]; linarith)
          rw [hXs1] at this
          have := (abs_lt.mp this).1
          linarith
    rw [if_pos hcond]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlim : ENNReal.ofReal (Real.exp (-(q * S))) ≤ Gfun q k ε (postPath X t0 ω) := by
    have hc : Continuous fun η : ℝ => ENNReal.ofReal (Real.exp (-(q * (S + η)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have ht : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (-(q * (S + η))))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.exp (-(q * S))))) := by
      have := hc.tendsto 0
      simp only [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη using key η hη.1 hη.2
  show ENNReal.ofReal (Real.exp (-q * s1)) ≤ _
  have e : Real.exp (-q * s1) = Real.exp (-(q * t0)) * Real.exp (-(q * S)) := by
    rw [← Real.exp_add]; congr 1; rw [hSdef]; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right hlim _

theorem discount_le_one {q : ℝ} (hq : 0 ≤ q) (T : WithTop ℝ≥0) : Exit.discount q T ≤ 1 := by
  cases T with
  | top => exact zero_le_one
  | coe t =>
    show Real.exp (-q * t) ≤ 1
    rw [Real.exp_le_one_iff]
    have := t.2
    nlinarith

theorem gapD_nonneg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q k ε : ℝ) (ω : Ω) : 0 ≤ gapD X q k ε ω := by
  unfold gapD
  split_ifs
  · exact discount_nonneg _ _
  · exact le_rfl

noncomputable def Tps {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ t ∈ {t : ℝ≥0 | 0 < t ∧ c < X t ω}, (t : WithTop ℝ≥0)

theorem Tplus_le_Tps {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) :
    Exit.Tplus 0 X c ω ≤ Tps X c ω := by
  unfold Exit.Tplus Tps
  exact biInf_mono fun t ht => ⟨ht.1, by rw [zero_add]; exact ht.2.le⟩

theorem Tps_le_Tplus {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {c c' : ℝ} (h : c < c') (ω : Ω) :
    Tps X c ω ≤ Exit.Tplus 0 X c' ω := by
  unfold Exit.Tplus Tps
  exact biInf_mono fun t ht => ⟨ht.1, by have := ht.2; rw [zero_add] at this; linarith⟩

theorem Tps_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (c : ℝ) : IsStoppingTime 𝓕 (Tps X c) := by
  have hL := hX.isSNLevy
  have := hX.right_continuous_filtration
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  have hset : {ω | Tps X c ω < t} =
      ⋃ r : ℚ, {ω | 0 < r ∧ (r : ℝ) < t ∧ c < X (Real.toNNReal r) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    unfold Tps
    simp only [iInf_lt_iff]
    constructor
    · rintro ⟨s, ⟨hs0, hsc⟩, hst⟩
      have hst' : (s : ℝ) < t := by exact_mod_cast WithTop.coe_lt_coe.mp hst
      obtain ⟨δ, hδ, hball⟩ := rc_ball hL ω s (by linarith : 0 < X s ω - c)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hst' (by linarith : (s : ℝ) < s + δ))
      have hrpos : (0 : ℝ) < r := lt_of_le_of_lt s.2 hr1
      have hv : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hrpos.le
      have hsv : s ≤ Real.toNNReal r := by rw [← NNReal.coe_le_coe, hv]; exact hr1.le
      have := hball _ hsv (by rw [hv]; exact (lt_min_iff.mp hr2).2)
      have := (abs_lt.mp this).1
      exact ⟨r, by exact_mod_cast hrpos, (lt_min_iff.mp hr2).1, by linarith⟩
    · rintro ⟨r, hr0, hrt, hc⟩
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
      have hv : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hrpos.le
      refine ⟨Real.toNNReal r, ⟨Real.toNNReal_pos.mpr hrpos, hc⟩, ?_⟩
      refine WithTop.coe_lt_coe.mpr ?_
      rw [← NNReal.coe_lt_coe, hv]; exact hrt
  rw [hset]
  refine MeasurableSet.iUnion fun r => ?_
  by_cases h : 0 < r ∧ (r : ℝ) < t
  · have hrpos : (0 : ℝ) < r := by exact_mod_cast h.1
    have hle : Real.toNNReal r ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrpos.le]; exact h.2.le
    have hm : Measurable[𝓕 t] (X (Real.toNNReal r)) :=
      (hX.adapted (Real.toNNReal r)).mono (𝓕.mono hle) le_rfl
    have heq : {ω | 0 < r ∧ (r : ℝ) < t ∧ c < X (Real.toNNReal r) ω} =
        X (Real.toNNReal r) ⁻¹' Ioi c := by
      ext ω; simp [h]
    rw [heq]; exact hm measurableSet_Ioi
  · have heq : {ω | 0 < r ∧ (r : ℝ) < t ∧ c < X (Real.toNNReal r) ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hh => h ⟨hh.1, hh.2.1⟩
    rw [heq]; exact @MeasurableSet.empty _ (𝓕 t)

theorem gap_le {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q k ε : ℝ} (hq : 0 < q) (hk : 0 < k) (hε : 0 < ε) (hεk : ε ≤ k / 2) :
    ∫ ω, gapD X q k ε ω ∂P ≤
      (1 - WW P X q (k - ε) / WW P X q (k + ε)) * (WW P X q (2 * ε) / WW P X q (2 * ε + k / 2)) := by
  have hXL := hX.isSNLevy
  have hεk' : ε < k := by linarith
  set T' := Exit.Tminus 0 X (ε - k) with hT'def
  set Tp := Tps X ε with hTpdef
  have hT' : IsStoppingTime 𝓕 T' := S_Tminus_isStoppingTime 𝓕 P X hX 0 (ε - k)
  have hTp : IsStoppingTime 𝓕 Tp := Tps_isStoppingTime 𝓕 P X hX ε
  set τ := finT T' with hτdef
  have hτ : Measurable τ := measurable_finT 𝓕 T' hT'
  set A : Set Ω := {ω | T' ω < Tp ω} with hAdef
  have hA' : MeasurableSet[hT'.measurableSpace] A := by
    have h := IsStoppingTime.measurableSet_stopping_time_le hTp hT'
    have : A = {ω | Tp ω ≤ T' ω}ᶜ := by ext ω; simp [hAdef, not_le]
    rw [this]; exact h.compl
  have hAm : MeasurableSet A := hT'.measurableSpace_le A hA'
  have hAV : ∀ S : Set ℝ≥0, MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] (A ∩ τ ⁻¹' S ∩ {ω | τ ω ≤ t}) := by
    intro S hS t
    have heq : A ∩ τ ⁻¹' S ∩ {ω | τ ω ≤ t} =
        (A ∩ {ω | T' ω ≤ t}) ∩ (fun ω => Shared.stopAt t (T' ω)) ⁻¹' S := by
      ext ω
      simp only [hAdef, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
      by_cases hAω : T' ω < Tp ω
      · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hAω)
        have hfin : τ ω = t0 := by simp only [hτdef, finT]; rw [← ht0]; rfl
        rw [hfin, ← ht0]
        have hst : Shared.stopAt t (t0 : WithTop ℝ≥0) = min t t0 := rfl
        rw [hst]
        constructor
        · rintro ⟨⟨hA, hS'⟩, hle⟩
          refine ⟨⟨hA, WithTop.coe_le_coe.2 hle⟩, ?_⟩
          rwa [min_eq_right hle]
        · rintro ⟨⟨hA, hle⟩, hS'⟩
          have hle' := WithTop.coe_le_coe.1 hle
          rw [min_eq_right hle'] at hS'
          exact ⟨⟨hA, hS'⟩, hle'⟩
      · simp [hAω]
    rw [heq]
    exact (((hT'.measurableSet A).mp hA').2 t).inter (sm_measurable_stopAt 𝓕 T' hT' t hS)
  set F : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ)))) * Gfun q k ε z.2 with hFdef
  have hm1 : Measurable fun v : ℝ≥0 => ENNReal.ofReal (Real.exp (-(q * (v : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_coe_nnreal_real).neg))
  have hF : Measurable F := (hm1.comp measurable_fst).mul ((measurable_Gfun q k ε).comp measurable_snd)
  have hSM := sm_freeze 𝓕 P X hX τ hτ hAm hτ hAV hF

  obtain ⟨iR, eR⟩ := up_ratio 𝓕 P X hX hq (x := 2 * ε) (h := k / 2) (by linarith) (by linarith)
  have hInn : ∀ ω, 0 ≤ (if Exit.Tplus 0 X (k / 2) ω < Exit.Tminus 0 X (-(2 * ε)) ω
      then Exit.discount q (Exit.Tplus 0 X (k / 2) ω) else 0) := by
    intro ω; split_ifs
    · exact discount_nonneg _ _
    · exact le_rfl
  set R2 := WW P X q (2 * ε) / WW P X q (2 * ε + k / 2) with hR2def
  have hfresh : ∫⁻ ω', Gfun q k ε (fun u => X u ω') ∂P ≤ ENNReal.ofReal R2 := by
    calc _ ≤ ∫⁻ ω', ENNReal.ofReal (if Exit.Tplus 0 X (k / 2) ω' < Exit.Tminus 0 X (-(2 * ε)) ω'
            then Exit.discount q (Exit.Tplus 0 X (k / 2) ω') else 0) ∂P :=
          lintegral_mono fun ω' => Gfun_le_fresh hXL hq hk hε ω'
      _ = ENNReal.ofReal (∫ ω', (if Exit.Tplus 0 X (k / 2) ω' < Exit.Tminus 0 X (-(2 * ε)) ω'
            then Exit.discount q (Exit.Tplus 0 X (k / 2) ω') else 0) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal iR (Eventually.of_forall hInn)).symm
      _ = ENNReal.ofReal R2 := by rw [eR]
  have hR2 : 0 ≤ R2 := by rw [← eR]; exact integral_nonneg hInn

  obtain ⟨i2, e2⟩ := up_ratio 𝓕 P X hX hq (x := k - ε) (h := 2 * ε) (by linarith) (by linarith)
  rw [show k - ε + 2 * ε = k + ε by ring] at e2
  set R1 := WW P X q (k - ε) / WW P X q (k + ε) with hR1def
  have hd2le : ∀ ω, (if Exit.Tplus 0 X (2 * ε) ω < Exit.Tminus 0 X (-(k - ε)) ω then Exit.discount q (Exit.Tplus 0 X (2 * ε) ω) else 0) ≤ 1 := by
    intro ω; split_ifs
    · exact discount_le_one hq.le _
    · exact zero_le_one
  have hfirst : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(q * (τ ω : ℝ)))) ∂P ≤
      ENNReal.ofReal (1 - R1) := by
    rw [← lintegral_indicator hAm]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal
            (1 - (if Exit.Tplus 0 X (2 * ε) ω < Exit.Tminus 0 X (-(k - ε)) ω then Exit.discount q (Exit.Tplus 0 X (2 * ε) ω) else 0)) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω]
            have hω' : T' ω < Tp ω := hω
            rw [if_neg (by rw [show -(k - ε) = ε - k by ring]; exact not_lt.mpr (lt_of_lt_of_le hω' (Tps_le_Tplus X (by linarith) ω)).le), sub_zero]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.exp_le_one_iff]
            have := (τ ω).2
            nlinarith
          · rw [indicator_of_notMem hω]; exact bot_le
      _ = ENNReal.ofReal (∫ ω,
            (1 - (if Exit.Tplus 0 X (2 * ε) ω < Exit.Tminus 0 X (-(k - ε)) ω then Exit.discount q (Exit.Tplus 0 X (2 * ε) ω) else 0)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).sub i2)
            (Eventually.of_forall fun ω => sub_nonneg.mpr (hd2le ω))).symm
      _ = ENNReal.ofReal (1 - R1) := by
          rw [integral_sub (integrable_const 1) i2, e2]; simp
  have hR1 : 0 ≤ 1 - R1 := by
    have hWk := S_W_pos_pf 𝓕 P X hX hq (by linarith : 0 < k + ε)
    rw [hR1def, sub_nonneg, div_le_one hWk]
    exact S_W_mono_pf 𝓕 P X hX hq (by linarith)

  obtain ⟨i1', _⟩ := up_ratio 𝓕 P X hX hq (x := k) (h := ε) hk hε
  obtain ⟨i2g, _⟩ := up_ratio 𝓕 P X hX hq (x := k - ε) (h := ε) (by linarith) hε
  have hfun : (fun ω => gapD X q k ε ω) = fun ω =>
      (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-k) ω then Exit.discount q (Exit.Tplus 0 X ε ω)
        else 0) -
      (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-(k - ε)) ω then
        Exit.discount q (Exit.Tplus 0 X ε ω) else 0) :=
    funext (gapD_eq hXL hε hεk')
  have hgi : Integrable (fun ω => gapD X q k ε ω) P := by rw [hfun]; exact i1'.sub i2g
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (gapD_nonneg X q k ε))
    hgi.aestronglyMeasurable]
  have hchain : ∫⁻ ω, ENNReal.ofReal (gapD X q k ε ω) ∂P ≤
      ENNReal.ofReal (1 - R1) * ENNReal.ofReal R2 := by
    calc _ ≤ ∫⁻ ω, A.indicator (fun ω => F (τ ω, postPath X (τ ω) ω)) ω ∂P := by
          refine lintegral_mono fun ω => ?_
          unfold gapD
          split_ifs with hg
          · rw [indicator_of_mem (show ω ∈ A from lt_of_lt_of_le hg.1 (Tplus_le_Tps X ε ω))]
            exact gap_le_F hXL hq hk hε hεk' ω hg.1 hg.2
          · rw [ENNReal.ofReal_zero]; exact bot_le
      _ = ∫⁻ ω in A, F (τ ω, postPath X (τ ω) ω) ∂P := lintegral_indicator hAm _
      _ = ∫⁻ ω in A, ∫⁻ ω', F (τ ω, fun u => X u ω') ∂P ∂P := hSM
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(q * (τ ω : ℝ)))) * ENNReal.ofReal R2 ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [hFdef]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = (∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(q * (τ ω : ℝ)))) ∂P) * ENNReal.ofReal R2 :=
          lintegral_mul_const _ (hm1.comp hτ)
      _ ≤ ENNReal.ofReal (1 - R1) * ENNReal.ofReal R2 := by gcongr
  calc _ ≤ (ENNReal.ofReal (1 - R1) * ENNReal.ofReal R2).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hchain
    _ = (1 - R1) * R2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR1, ENNReal.toReal_ofReal hR2]

theorem S_W_diff_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (WW P X q) x := by
  have hpos : ∀ y, 0 < y → 0 < WW P X q y := fun y hy => S_W_pos_pf 𝓕 P X hX hq hy
  have hmono := S_W_mono_pf 𝓕 P X hX hq
  have hcv := S_W_logconcave_pf 𝓕 P X hX hq
  have hgap : ∀ ε, 0 < ε → ε < x →
      ∫ ω, gapD X q x ε ω ∂P = WW P X q x / WW P X q (x + ε) - WW P X q (x - ε) / WW P X q x := by
    intro ε hε hεx
    obtain ⟨i1, e1⟩ := up_ratio 𝓕 P X hX hq hx hε
    obtain ⟨i2, e2⟩ := up_ratio 𝓕 P X hX hq (by linarith : 0 < x - ε) hε
    rw [show x - ε + ε = x by ring] at e2
    have hfun : (fun ω => gapD X q x ε ω) = fun ω =>
        (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-x) ω then Exit.discount q (Exit.Tplus 0 X ε ω)
          else 0) -
        (if Exit.Tplus 0 X ε ω < Exit.Tminus 0 X (-(x - ε)) ω then
          Exit.discount q (Exit.Tplus 0 X ε ω) else 0) :=
      funext (gapD_eq hX.isSNLevy hε hεx)
    rw [hfun, integral_sub i1 i2, e1, e2]
  by_cases hBV : ∃ c > 0, ∀ y > 0, c ≤ WW P X q y
  · exact diff_of_gap hx hpos hmono hcv _ hgap (S_gap_BV 𝓕 P X hX hS hq hx hBV)
  apply diff_of_gap hx hpos hmono hcv _ hgap
  push Not at hBV
  set W := WW P X q with hWdef
  have hWx := hpos x hx
  have hWx2 := hpos (x / 2) (by linarith)

  have hW2 : Tendsto (fun ε => W (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact lt_of_lt_of_le ha (hpos _ (by simp only [mem_Ioi] at hε; linarith)).le
    · obtain ⟨y0, hy0, hlt⟩ := hBV a ha
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < y0 / 2 by linarith)] with ε hε
      exact lt_of_le_of_lt (hmono (by linarith [hε.2])) hlt
  set D := (Real.log (W x) - Real.log (W (x / 2))) / (x / 2) with hDdef
  have hfc : ConvexOn ℝ (Ioi 0) (-fun y => Real.log (W y)) := hcv.neg
  have hup : ∀ ε, 0 < ε → ε ≤ x / 2 → (∫ ω, gapD X q x ε ω ∂P) / ε ≤ 2 * D * (W (2 * ε) / W (x / 2)) := by
    intro ε hε hεx
    have hWe := hpos (x - ε) (by linarith)
    have hsec := hfc.secant_mono (a := x) (x := x / 2) (y := x - ε) (by simp only [mem_Ioi]; linarith)
      (by simp only [mem_Ioi]; linarith) (by simp only [mem_Ioi]; linarith) (by linarith)
      (by linarith) (by linarith)
    simp only [Pi.neg_apply] at hsec
    rw [show x / 2 - x = -(x / 2) by ring, show x - ε - x = -ε by ring] at hsec
    rw [div_neg, div_neg, neg_le_neg_iff] at hsec

    have h1 : Real.log (W x) - Real.log (W (x - ε)) ≤ ε * D := by
      rw [hDdef]
      have := hsec
      rw [div_le_div_iff₀ hε (by linarith)] at this
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      linarith
    have hWp := hpos (x + ε) (by linarith)
    have h2 : 1 - W (x - ε) / W (x + ε) ≤ 2 * (Real.log (W x) - Real.log (W (x - ε))) := by
      have := Real.add_one_le_exp (Real.log (W (x - ε)) - Real.log (W (x + ε)))
      rw [Real.exp_sub, Real.exp_log hWe, Real.exp_log hWp] at this
      have hrm := ratio_mono 𝓕 P X hX hq (x := x - ε) (y := x) (h := ε) (by linarith) (by linarith) hε
      rw [show x - ε + ε = x by ring] at hrm
      have hl := Real.log_le_log (div_pos hWe hWx) hrm
      rw [Real.log_div hWe.ne' hWx.ne', Real.log_div hWx.ne' hWp.ne'] at hl
      linarith
    have hr1 : 0 ≤ 1 - W (x - ε) / W (x + ε) := by
      rw [sub_nonneg, div_le_one hWp]; exact hmono (by linarith)
    have hD : 0 ≤ D := by
      have : 0 ≤ ε * D := by linarith
      by_contra hneg
      push Not at hneg
      nlinarith
    have hg := gap_le 𝓕 P X hX hq hx hε hεx
    have hW2e := hpos (2 * ε) (by linarith)
    have hR : W (2 * ε) / W (2 * ε + x / 2) ≤ W (2 * ε) / W (x / 2) :=
      div_le_div_of_nonneg_left hW2e.le hWx2 (hmono (by linarith))
    have hR0 : 0 ≤ W (2 * ε) / W (2 * ε + x / 2) := div_nonneg hW2e.le (hpos _ (by linarith)).le
    rw [div_le_iff₀ hε]
    calc (∫ ω, gapD X q x ε ω ∂P) ≤ (1 - W (x - ε) / W (x + ε)) * (W (2 * ε) / W (2 * ε + x / 2)) := hg
      _ ≤ (2 * (ε * D)) * (W (2 * ε) / W (x / 2)) :=
          mul_le_mul (h2.trans (by linarith)) hR hR0 (by positivity)
      _ = 2 * D * (W (2 * ε) / W (x / 2)) * ε := by ring
  have hlo : ∀ ε, 0 < ε → 0 ≤ (∫ ω, gapD X q x ε ω ∂P) / ε := by
    intro ε hε
    refine div_nonneg (integral_nonneg fun ω => ?_) hε.le
    unfold gapD
    split_ifs
    · exact discount_nonneg _ _
    · exact le_rfl
  have hlim : Tendsto (fun ε => 2 * D * (W (2 * ε) / W (x / 2))) (𝓝[>] 0) (𝓝 0) := by
    have := (hW2.div_const (W (x / 2))).const_mul (2 * D)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hlo ε hε
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x / 2 by linarith)] with ε hε
    exact hup ε hε.1 hε.2.le


end Avram2004.EX.SHAPE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (WW P X q) x :=
  @Avram2004.EX.SHAPE.S_W_diff_pf Ω m 𝓕 P _ X hX hS q hq x hx
