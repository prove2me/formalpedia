-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.lemma_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:49:38.922281+00:00
-- url     : https://prove2.me/submissions/490699a1-8e17-478a-a6f9-54b54caefc5e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction
import Theorems.hex_a8.hex_51.Thm_ReflectedRWLDP_SamplePath_theorem_2_3
import Theorems.hex_db.hex_f6.Thm_ReflectedRWLDP_SamplePath_proposition_4_1

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_Lemma31

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### `speedLog` asymptotics -/

lemma speedLog_eq_real {s : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    speedLog s q = ((Real.log q.toReal / s : ℝ) : EReal) := by
  unfold speedLog
  rw [ENNReal.log_pos_real hq0 hqt, ← EReal.coe_mul]
  congr 1
  ring

lemma speedLog_zero {s : ℝ} (hs : 0 < s) : speedLog s 0 = ⊥ := by
  unfold speedLog
  rw [ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.mpr hs)

lemma speedLog_mono {s : ℝ} (hs : 0 < s) {q q' : ℝ≥0∞} (h : q ≤ q') :
    speedLog s q ≤ speedLog s q' := by
  unfold speedLog
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log h)
    (by exact_mod_cast (inv_pos.mpr hs).le)

lemma real_of_tendsto_speedLog {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) {a : ℕ → ℝ≥0∞}
    (hat : ∀ n, a n ≠ ⊤) {A : ℝ}
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal))) :
    (∀ᶠ n in atTop, a n ≠ 0) ∧
      Tendsto (fun n => Real.log (a n).toReal / s n) atTop (𝓝 A) := by
  have hne : ∀ᶠ n in atTop, speedLog (s n) (a n) ≠ ⊥ :=
    ha.eventually (eventually_ne_nhds (EReal.coe_ne_bot A))
  have h0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [hne, hs] with n h1 h2 h3
    rw [h3, speedLog_zero h2] at h1
    exact h1 rfl
  refine ⟨h0, ?_⟩
  apply EReal.tendsto_coe.mp
  refine ha.congr' ?_
  filter_upwards [h0] with n hn
  exact speedLog_eq_real hn (hat n)

/-- If `s_n⁻¹ log a_n → A` and `s_n⁻¹ log b_n → B` with `B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) (hbt : ∀ n, b n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : Tendsto (fun n => speedLog (s n) (b n)) atTop (𝓝 (B : EReal)))
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  obtain ⟨hb0, hbr⟩ := real_of_tendsto_speedLog hs0 hbt hb
  have h1 : ∀ᶠ n in atTop,
      Real.log (b n).toReal / s n - Real.log (a n).toReal / s n < (B - A) / 2 :=
    (hbr.sub har).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, s n * ((B - A) / 2) < -Real.log 2 :=
    (hs.atTop_mul_const_of_neg (by linarith : (B - A) / 2 < 0)).eventually
      (eventually_lt_atBot _)
  -- eventually `2 b_n ≤ a_n`, hence `a_n / 2 ≤ d_n`
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb0, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbpos : 0 < (b n).toReal := ENNReal.toReal_pos e5 (hbt n)
    have hlog : Real.log (b n).toReal - Real.log (a n).toReal < -Real.log 2 := by
      have : (Real.log (b n).toReal - Real.log (a n).toReal) =
          s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n) := by
        field_simp
      rw [this]
      calc s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n)
          ≤ s n * ((B - A) / 2) := mul_le_mul_of_nonneg_left e1.le e3.le
        _ < -Real.log 2 := e2
    have h2b : 2 * (b n).toReal < (a n).toReal := by
      have : Real.log (2 * (b n).toReal) < Real.log (a n).toReal := by
        rw [Real.log_mul (by norm_num) hbpos.ne']; linarith
      exact (Real.log_lt_log_iff (by positivity) hapos).mp this
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt (hbt n)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt n⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1


/-! ### The map `Υ(x) = x 𝟙_{{1}}` -/

/-- `Υ(x) = x 𝟙_{{1}}` as an element of `𝔻[0,1]`. -/
noncomputable def Ups (x : ℝ) : DPath 1 := stepPath 1 (fun k => if k = 1 then x else 0)

lemma clamp01_eq_one_iff {t : ℝ} : clamp01 t = 1 ↔ 1 ≤ t := by
  unfold clamp01
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : max 0 (min t 1) < 1 := max_lt (by norm_num) (min_lt_iff.mpr (Or.inl hc))
    linarith
  · intro h; rw [min_eq_right h]; norm_num

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma floor_mul_clamp_eq_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ⌊(n : ℝ) * clamp01 t⌋₊ = n ↔ 1 ≤ t := by
  rw [← clamp01_eq_one_iff]
  have hc := clamp01_mem t
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hc1
    have hlt : clamp01 t < 1 := lt_of_le_of_ne hc.2 hc1
    have : (n : ℝ) * clamp01 t < n := by nlinarith
    have := (Nat.floor_lt (mul_nonneg hnpos.le hc.1)).mpr this
    omega
  · intro h; rw [h, mul_one, Nat.floor_natCast]

lemma Ups_apply (x t : ℝ) : (Ups x : ℝ → ℝ) t = if 1 ≤ t then x else 0 := by
  show (fun k => if k = 1 then x else 0) ⌊((1:ℕ) : ℝ) * clamp01 t⌋₊ = _
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff le_rfl t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff le_rfl t).mp h')), if_neg h]

lemma Sbar_eq_Ups {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Sbar U p n ω = Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) := by
  apply Subtype.ext
  funext t
  show (fun k => if k = n then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) ⌊(n : ℝ) * clamp01 t⌋₊ =
    (Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) : ℝ → ℝ) t
  rw [Ups_apply]
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff hn t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff hn t).mp h')), if_neg h]

lemma leftLim0_Ups (x : ℝ) {t : ℝ} (ht : t ≤ 1) : leftLim0 (Ups x) t = 0 := by
  unfold leftLim0
  split_ifs with h0
  · rfl
  · apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Ups_apply, if_neg (by intro h; exact absurd (lt_of_lt_of_le (mem_Iio.mp hs) ht) (not_lt.mpr h))]

/-- The parametrization of `Γ′(x 𝟙_{{1}})`. -/
lemma isParam_Ups (x : ℝ) :
    IsParam (Ups x) (fun s => x * max 0 (2 * s - 1)) (fun s => min (2 * s) 1) := by
  refine ⟨by fun_prop, by fun_prop, ?_, ?_⟩
  · ext ⟨u, t⟩
    simp only [mem_image, extGraph, mem_setOf_eq, Prod.mk.injEq, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      have ht0 : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) (by norm_num)
      refine ⟨⟨ht0, min_le_right _ _⟩, ?_⟩
      rw [leftLim0_Ups x (min_le_right _ _), Ups_apply]
      by_cases h : 2 * s ≤ 1
      · have : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
        rw [this, mul_zero]
        split_ifs <;> simp [le_max_left, min_le_left]
      · push Not at h
        rw [min_eq_right h.le, if_pos le_rfl, max_eq_right (by linarith)]
        have h1 : 0 ≤ 2 * s - 1 := by linarith
        have h2 : 2 * s - 1 ≤ 1 := by linarith [hs.2]
        rcases le_total 0 x with hx | hx
        · rw [min_eq_left hx, max_eq_right hx]
          exact ⟨mul_nonneg hx h1, by nlinarith⟩
        · rw [min_eq_right hx, max_eq_left hx]
          exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨ht0, ht1⟩, hu⟩
      rw [leftLim0_Ups x ht1, Ups_apply] at hu
      rcases lt_or_eq_of_le ht1 with ht1 | rfl
      · rw [if_neg (not_le.mpr ht1), min_self, max_self] at hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [hu0, max_eq_left (by linarith), mul_zero]
        · rw [min_eq_left (by linarith)]; ring
      · rw [if_pos le_rfl] at hu
        rcases eq_or_ne x 0 with hx | hx
        · subst hx
          simp only [min_self, max_self] at hu
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
          · rw [zero_mul]; exact le_antisymm hu.1 hu.2
          · norm_num
        · have hr : u / x ∈ Icc (0:ℝ) 1 := by
            rcases lt_or_gt_of_ne hx with hx | hx
            · rw [min_eq_right hx.le, max_eq_left hx.le] at hu
              exact ⟨div_nonneg_of_nonpos hu.2 hx.le, (div_le_one_of_neg hx).mpr hu.1⟩
            · rw [min_eq_left hx.le, max_eq_right hx.le] at hu
              exact ⟨div_nonneg hu.1 hx.le, (div_le_one hx).mpr hu.2⟩
          refine ⟨(u / x + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, ?_⟩
          · rw [max_eq_right (by linarith [hr.1])]
            field_simp
            ring
          · rw [min_eq_right (by linarith [hr.1])]
  · intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with h | h
    · left; rw [h]
    by_cases hc : 2 * s₁ < 1
    · right; left
      simp only
      rw [min_eq_left hc.le]
      exact lt_min (by linarith) hc
    · push Not at hc
      have e1 : min (2 * s₁) 1 = 1 := min_eq_right hc
      have e2 : min (2 * s₂) 1 = 1 := min_eq_right (by linarith)
      rcases eq_or_ne x 0 with hx | hx
      · left; simp [hx, e1, e2]
      · right; right
        simp only [e1, e2, leftLim0_Ups x le_rfl, zero_sub, abs_neg, true_and]
        rw [max_eq_right (by linarith), max_eq_right (by linarith), abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₁ - 1),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₂ - 1)]
        exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hx)

lemma dM1_le_of_param' {T : ℝ} {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t)
    (hq : IsParam ζ v r) : dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `Υ` is `1`-Lipschitz into `(𝔻[0,1], d_{M₁′})`. -/
theorem dM1_Ups_le (x y : ℝ) : dM1 (Ups x) (Ups y) ≤ ENNReal.ofReal |x - y| := by
  refine le_trans (dM1_le_of_param' (isParam_Ups x) (isParam_Ups y)) ?_
  have h0 : supDist 1 (fun s => min (2 * s) 1) (fun s => min (2 * s) 1) = 0 := by
    unfold supDist; simp
  rw [h0, add_zero]
  unfold supDist
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (le_max_left 0 (2 * s - 1))]
  have : max 0 (2 * s - 1) ≤ 1 := max_le (by norm_num) (by linarith [hs.2])
  nlinarith [abs_nonneg (x - y)]


/-! ### Lemma 3.1 from Theorem 2.3 -/

lemma alpha_pos' {p : ℝ} (hp : 0 < p) : 0 < alpha p := by
  unfold alpha; positivity

lemma chain_nonneg' {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma V_chain_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) (n : ℕ) :
    0 ≤ V (chain U ω) p n :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (chain_nonneg' U ω i) p

lemma Ups_mem_DOne {x : ℝ} (hx : 0 ≤ x) : Ups x ∈ DOne := by
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [Ups_apply]
  by_cases h : 1 ≤ t
  · have : t = 1 := le_antisymm ht.2 h
    rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
      mul_zero]

lemma eq_Ups_of_mem_DOne {ζ : DPath 1} (hζ : ζ ∈ DOne) : ∃ x : ℝ, 0 ≤ x ∧ ζ = Ups x := by
  obtain ⟨x, hx, hval⟩ := hζ
  refine ⟨x, hx, Subtype.ext (funext fun t => ?_)⟩
  show ζ t = (Ups x : ℝ → ℝ) t
  rw [Ups_apply]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [ζ.2.2.2.1 t h0, hval 0 ⟨le_rfl, by norm_num⟩, if_neg (by linarith),
      indicator_of_notMem (by simp), mul_zero]
  rcases le_or_gt t 1 with h1 | h1
  · rw [hval t ⟨h0, h1⟩]
    by_cases h : 1 ≤ t
    · have : t = 1 := le_antisymm h1 h
      rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
        mul_zero]
  · rw [ζ.2.2.2.2 t h1, hval 1 ⟨by norm_num, le_rfl⟩, if_pos h1.le,
      indicator_of_mem (mem_singleton 1), mul_one]

lemma rateS_Ups {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    rateS P U p (Ups x) = Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p) := by
  unfold rateS
  rw [if_pos (Ups_mem_DOne hx)]
  have h1 : (Ups x : ℝ → ℝ) 1 = x := by rw [Ups_apply, if_pos le_rfl]
  have h2 : Function.leftLim (Ups x : ℝ → ℝ) 1 = 0 := by
    have := leftLim0_Ups x (le_refl (1:ℝ))
    unfold leftLim0 at this
    rwa [if_neg one_ne_zero] at this
  rw [h1, h2, sub_zero]

lemma neg_coe_iInf_le {ι : Type*} {s : Set ι} {f : ι → ℝ≥0∞} {L : EReal}
    (h : ∀ i ∈ s, -((f i : ℝ≥0∞) : EReal) ≤ L) :
    -(((⨅ i ∈ s, f i : ℝ≥0∞)) : EReal) ≤ L := by
  rw [EReal.neg_le]
  have h' : ∀ i ∈ s, -L ≤ ((f i : ℝ≥0∞) : EReal) := fun i hi => EReal.neg_le.mp (h i hi)
  generalize -L = m at h' ⊢
  induction m using EReal.rec with
  | bot => exact bot_le
  | top =>
    have : ∀ i ∈ s, f i = ⊤ := fun i hi => by
      have := h' i hi
      rw [top_le_iff] at this
      exact EReal.coe_ennreal_eq_top_iff.mp this
    have : (⨅ i ∈ s, f i) = ⊤ := by simp only [iInf_eq_top]; exact this
    rw [this]; simp
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · exact le_trans (by exact_mod_cast hr) (EReal.coe_ennreal_nonneg _)
    · have hr' : ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le]
      rw [hr'] at h' ⊢
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (le_iInf₂ fun i hi => EReal.coe_ennreal_le_coe_ennreal_iff.mp (h' i hi))

/-- **Lemma 3.1** from **Theorem 2.3** and `B*₀ ∈ (0,∞)` (proof on pp. 9–10). -/
theorem lemma_3_1_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p)
    (h23 : ∀ b : ℝ, 0 ≤ b → Tendsto (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | (n : ℝ) * b ≤ V (chain U ω) p n}))
      atTop (𝓝 (-((Bstar P U p 0 * ENNReal.ofReal (b ^ alpha p) : ℝ≥0∞) : EReal))))
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    SatisfiesLDP P (Sbar U p) dM1 (fun n => (n : ℝ) ^ alpha p) (rateS P U p) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  set X : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * V (chain U ω) p n with hXdef
  have hX0 : ∀ n ω, 0 ≤ X n ω := fun n ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
  have hSX : ∀ n : ℕ, 1 ≤ n → ∀ ω, Sbar U p n ω = Ups (X n ω) := fun n hn ω =>
    Sbar_eq_Ups U p hn ω
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  -- a small real radius inside a positive `ε`
  have hrad : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    intro ε hε
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    exact ⟨r, ENNReal.ofReal_pos.mp hr0, hr⟩
  constructor
  · -- lower bound
    intro G hG
    apply neg_coe_iInf_le
    intro ζ hζ
    by_cases hD : ζ ∈ DOne
    swap
    · have : rateS P U p ζ = ⊤ := by unfold rateS; rw [if_neg hD]
      rw [this]; simp
    obtain ⟨x, hx0, rfl⟩ := eq_Ups_of_mem_DOne hD
    rw [rateS_Ups P U p hx0]
    obtain ⟨ε, hε, hball⟩ := hG _ hζ
    obtain ⟨r, hr, hrε⟩ := hrad ε hε
    have hfin : ∀ y : ℝ, Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) ≠ ⊤ := fun y =>
      ENNReal.mul_ne_top hBt.ne ENNReal.ofReal_ne_top
    set A := (Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p)).toReal
    set B := (Bstar P U p 0 * ENNReal.ofReal ((x + r) ^ alpha p)).toReal
    have hconv : ∀ y : ℝ, (-((Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) : ℝ≥0∞) : EReal)) =
        ((-(Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p)).toReal : ℝ) : EReal) := by
      intro y
      rw [EReal.coe_neg, EReal.coe_ennreal_toReal (hfin y)]
    have hAB : -B < -A := by
      simp only [A, B, neg_lt_neg_iff, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx0 _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 (by linarith) hα)
        (ENNReal.toReal_pos hB0.ne' hBt.ne)
    rw [hconv x]
    have ha := h23 x hx0
    rw [hconv x] at ha
    have hb := h23 (x + r) (by linarith)
    rw [hconv (x + r)] at hb
    refine le_liminf_speedLog_of_diff hs (fun n => measure_ne_top P _)
      (fun n => measure_ne_top P _) hAB ha hb ?_
    filter_upwards [hge1] with n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    simp only [mem_setOf_eq] at hω
    simp only [mem_union, mem_setOf_eq]
    by_cases hc : (n : ℝ) * (x + r) ≤ V (chain U ω) p n
    · exact Or.inr hc
    · left
      push Not at hc
      rw [hSX n hn ω]
      apply hball
      simp only [mem_setOf_eq]
      have e1 : x ≤ X n ω := (le_inv_mul_iff₀ hnpos).mpr hω
      have e2 : X n ω < x + r := (inv_mul_lt_iff₀ hnpos).mpr hc
      calc dM1 (Ups x) (Ups (X n ω)) ≤ ENNReal.ofReal |x - X n ω| := dM1_Ups_le _ _
        _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        _ < ε := hrε
  · -- upper bound
    intro F hF
    set Aset : Set ℝ := {x | 0 ≤ x ∧ Ups x ∈ F}
    by_cases hA : Aset.Nonempty
    swap
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hge1, hs0] with n hn hsn
      have : {ω | Sbar U p n ω ∈ F} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hω
        rw [hSX n hn ω] at hω
        exact hA ⟨X n ω, hX0 n ω, hω⟩
      rw [this, measure_empty, speedLog_zero hsn]
      exact bot_le
    set a := sInf Aset
    have hbdd : BddBelow Aset := ⟨0, fun y hy => hy.1⟩
    have ha0 : 0 ≤ a := le_csInf hA (fun y hy => hy.1)
    have haA : Ups a ∈ F := by
      by_contra hc
      obtain ⟨ε, hε, hball⟩ := hF (Ups a) hc
      obtain ⟨r, hr, hrε⟩ := hrad ε hε
      obtain ⟨x, hxA, hxlt⟩ := Real.lt_sInf_add_pos hA hr
      have hax : a ≤ x := csInf_le hbdd hxA
      have : Ups x ∈ Fᶜ := by
        apply hball
        simp only [mem_setOf_eq]
        calc dM1 (Ups a) (Ups x) ≤ ENNReal.ofReal |a - x| := dM1_Ups_le _ _
          _ ≤ ENNReal.ofReal r := by
            apply ENNReal.ofReal_le_ofReal
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ < ε := hrε
      exact this hxA.2
    calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Sbar U p n ω ∈ F})) atTop
        ≤ limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
            (P {ω | (n : ℝ) * a ≤ V (chain U ω) p n})) atTop := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hge1, hs0] with n hn hsn
          apply speedLog_mono hsn
          apply measure_mono
          intro ω hω
          simp only [mem_setOf_eq] at hω ⊢
          rw [hSX n hn ω] at hω
          have hle : a ≤ X n ω := csInf_le hbdd ⟨hX0 n ω, hω⟩
          exact (le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hle
      _ = -((Bstar P U p 0 * ENNReal.ofReal (a ^ alpha p) : ℝ≥0∞) : EReal) :=
          (h23 a ha0).limsup_eq
      _ ≤ -(((⨅ ζ ∈ F, rateS P U p ζ : ℝ≥0∞)) : EReal) := by
          rw [EReal.neg_le_neg_iff]
          apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          rw [← rateS_Ups P U p ha0]
          exact iInf₂_le _ haA

end ReflectedRWLDP.SamplePath

end Sec_Lemma31

open MeasureTheory ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    SatisfiesLDP P (Sbar U p) dM1 (fun n => (n : ℝ) ^ alpha p) (rateS P U p) := by
  have hy : (0:ℝ) < ybar P U p := by
    unfold ybar
    apply Real.rpow_pos_of_pos
    have h1 : 0 < |∫ ω, U 0 ω ∂P| := abs_pos.mpr h.mean_neg.ne
    have h2 : 0 < p + 1 := by linarith [h.p_pos]
    positivity
  obtain ⟨hB0, hBt⟩ := (proposition_4_1 P U p h).2.2 0 ⟨le_rfl, hy⟩
  exact lemma_3_1_of h (fun b hb => theorem_2_3 P U p h b hb) hB0 hBt
