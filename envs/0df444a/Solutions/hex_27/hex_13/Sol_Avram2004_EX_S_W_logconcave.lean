-- Prove2me | solution 1 for Avram2004.EX.S_W_logconcave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:11.560321+00:00
-- url     : https://prove2.me/submissions/dde87b92-ef04-45ab-8910-770c973befcb

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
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


end Avram2004.EX.SHAPE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (WW P X q x)) :=
  @Avram2004.EX.SHAPE.S_W_logconcave_pf Ω m 𝓕 P _ X hX q hq
