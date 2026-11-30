-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.diffusion_curve_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:59:35.960352+00:00
-- url     : https://prove2.me/submissions/a3fc5a71-d396-4a5e-b04c-95feca6a9d78

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_f1.hex_1b.Thm_PeskirShiryaev_LocalTime_LT_intClock_value
import Theorems.hex_9c.hex_5d.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_intClock
import Theorems.hex_e1.hex_ef.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_intClock_iff
import Theorems.hex_ae.hex_55.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_congr_clock
import Theorems.hex_21.hex_6b.Thm_PeskirShiryaev_LocalTime_LT_adapted_clockIntegral
import Theorems.hex_61.hex_e2.Thm_PeskirShiryaev_LocalTime_LT_isProgressive_comp
import Theorems.hex_70.hex_b2.Thm_PeskirShiryaev_LocalTime_LT_clm_sub
import Theorems.hex_db.hex_f8.Thm_PeskirShiryaev_LocalTime_LT_clm_congr
import Theorems.hex_0a.hex_af.Thm_PeskirShiryaev_LocalTime_LT_clm_fv_eq_zero
import Theorems.hex_5b.hex_72.Thm_PeskirShiryaev_LocalTime_LT_curve_formula_strong

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT.MainAux

open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

variable {Ω : Type*} [MeasurableSpace Ω]

def hatP (c : ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → ℝ → ℝ := fun t x => g t (max x (c t))

def hatM (c : ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → ℝ → ℝ := fun t x => g t (min x (c t))

lemma continuous_hatP {c : ℝ≥0 → ℝ} (hc : Continuous c) {g : ℝ≥0 → ℝ → ℝ}
    (hg : ContinuousOn (fun z : ℝ≥0 × ℝ => g z.1 z.2) {z | c z.1 ≤ z.2}) :
    Continuous (fun z : ℝ≥0 × ℝ => hatP c g z.1 z.2) := by
  have hm : Continuous (fun z : ℝ≥0 × ℝ => (z.1, max z.2 (c z.1))) :=
    continuous_fst.prodMk (continuous_snd.max (hc.comp continuous_fst))
  exact hg.comp_continuous hm (fun z => show c z.1 ≤ max z.2 (c z.1) from le_max_right _ _)

lemma continuous_hatM {c : ℝ≥0 → ℝ} (hc : Continuous c) {g : ℝ≥0 → ℝ → ℝ}
    (hg : ContinuousOn (fun z : ℝ≥0 × ℝ => g z.1 z.2) {z | z.2 ≤ c z.1}) :
    Continuous (fun z : ℝ≥0 × ℝ => hatM c g z.1 z.2) := by
  have hm : Continuous (fun z : ℝ≥0 × ℝ => (z.1, min z.2 (c z.1))) :=
    continuous_fst.prodMk (continuous_snd.min (hc.comp continuous_fst))
  exact hg.comp_continuous hm (fun z => show min z.2 (c z.1) ≤ c z.1 from min_le_right _ _)

noncomputable def glue (c : ℝ≥0 → ℝ) (gp gm gz : ℝ≥0 → ℝ → ℝ) : ℝ≥0 → ℝ → ℝ :=
  fun t x => if c t < x then gp t x else if x < c t then gm t x else gz t x

lemma measurable_glue {c : ℝ≥0 → ℝ} (hc : Continuous c) {gp gm gz : ℝ≥0 → ℝ → ℝ}
    (hp : Measurable (fun z : ℝ≥0 × ℝ => gp z.1 z.2))
    (hm : Measurable (fun z : ℝ≥0 × ℝ => gm z.1 z.2))
    (hz : Measurable (fun z : ℝ≥0 × ℝ => gz z.1 z.2)) :
    Measurable (fun z : ℝ≥0 × ℝ => glue c gp gm gz z.1 z.2) := by
  have h1 : MeasurableSet {z : ℝ≥0 × ℝ | c z.1 < z.2} :=
    measurableSet_lt (hc.measurable.comp measurable_fst) measurable_snd
  have h2 : MeasurableSet {z : ℝ≥0 × ℝ | z.2 < c z.1} :=
    measurableSet_lt measurable_snd (hc.measurable.comp measurable_fst)
  exact Measurable.ite h1 hp (Measurable.ite h2 hm hz)

variable {c : ℝ≥0 → ℝ} {F : ℝ≥0 → ℝ → ℝ}

lemma spaceAverage_eq (D : SideDerivatives c F) :
    D.spaceAverage = glue c (hatP c D.fxPlus) (hatM c D.fxMinus)
      (fun t x => (hatP c D.fxPlus t x + hatM c D.fxMinus t x) / 2) := by
  funext t x
  simp only [SideDerivatives.spaceAverage, glue, hatP, hatM]
  split_ifs with h1 h2
  · rw [max_eq_left h1.le]
  · rw [min_eq_left h2.le]
  · have : x = c t := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    subst this; simp

lemma timeAverage_eq (D : SideDerivatives c F) :
    D.timeAverage = glue c (hatP c D.ftPlus) (hatM c D.ftMinus)
      (fun t x => (hatP c D.ftPlus t x + hatM c D.ftMinus t x) / 2) := by
  funext t x
  simp only [SideDerivatives.timeAverage, glue, hatP, hatM]
  split_ifs with h1 h2
  · rw [max_eq_left h1.le]
  · rw [min_eq_left h2.le]
  · have : x = c t := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    subst this; simp

lemma secondOff_eq (D : SideDerivatives c F) :
    D.secondOff = glue c (hatP c D.fxxPlus) (hatM c D.fxxMinus) (fun _ _ => 0) := by
  funext t x
  simp only [SideDerivatives.secondOff, glue, hatP, hatM]
  split_ifs with h1 h2
  · rw [max_eq_left h1.le]
  · rw [min_eq_left h2.le]
  · rfl

lemma jumpOn_eq (D : SideDerivatives c F) :
    D.jumpOn = glue c (fun _ _ => 0) (fun _ _ => 0)
      (fun t x => hatP c D.fxPlus t x - hatM c D.fxMinus t x) := by
  funext t x
  simp only [SideDerivatives.jumpOn, glue, hatP, hatM]
  rcases lt_trichotomy x (c t) with h | h | h
  · rw [if_neg h.ne, if_neg (not_lt.2 h.le), if_pos h]
  · subst h; simp
  · rw [if_neg h.ne', if_pos h]

section Meas
variable (hc : Continuous c) (D : SideDerivatives c F)
include hc

lemma measurable_spaceAverage :
    Measurable (fun z : ℝ≥0 × ℝ => D.spaceAverage z.1 z.2) := by
  rw [spaceAverage_eq]
  have hp := (continuous_hatP hc D.cont_xp).measurable
  have hm := (continuous_hatM hc D.cont_xm).measurable
  exact measurable_glue hc hp hm ((hp.add hm).div_const 2)

lemma measurable_timeAverage :
    Measurable (fun z : ℝ≥0 × ℝ => D.timeAverage z.1 z.2) := by
  rw [timeAverage_eq]
  have hp := (continuous_hatP hc D.cont_tp).measurable
  have hm := (continuous_hatM hc D.cont_tm).measurable
  exact measurable_glue hc hp hm ((hp.add hm).div_const 2)

lemma measurable_secondOff :
    Measurable (fun z : ℝ≥0 × ℝ => D.secondOff z.1 z.2) := by
  rw [secondOff_eq]
  exact measurable_glue hc (continuous_hatP hc D.cont_xxp).measurable
    (continuous_hatM hc D.cont_xxm).measurable measurable_const

lemma measurable_jumpOn :
    Measurable (fun z : ℝ≥0 × ℝ => D.jumpOn z.1 z.2) := by
  rw [jumpOn_eq]
  exact measurable_glue hc measurable_const measurable_const
    ((continuous_hatP hc D.cont_xp).measurable.sub (continuous_hatM hc D.cont_xm).measurable)

end Meas

lemma abs_glue_le {gp gm gz : ℝ≥0 → ℝ → ℝ} (t : ℝ≥0) (x : ℝ) :
    |glue c gp gm gz t x| ≤ |gp t x| + |gm t x| + |gz t x| := by
  unfold glue
  split_ifs
  · linarith [abs_nonneg (gm t x), abs_nonneg (gz t x)]
  · linarith [abs_nonneg (gp t x), abs_nonneg (gz t x)]
  · linarith [abs_nonneg (gm t x), abs_nonneg (gp t x)]

lemma exists_bound_path {g : ℝ≥0 → ℝ → ℝ} (hg : Continuous (fun z : ℝ≥0 × ℝ => g z.1 z.2))
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    ∃ C, ∀ s ≤ t, |g s (x s)| ≤ C := by
  have hcont : Continuous (fun s : ℝ≥0 => g s (x s)) :=
    hg.comp (continuous_id.prodMk hx)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨C, fun s hs => by simpa [Real.norm_eq_abs] using hC s ⟨bot_le, hs⟩⟩

lemma exists_bound_path' {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    ∃ R, 0 ≤ R ∧ ∀ s ≤ t, |x s| ≤ R := by
  obtain ⟨C, hC⟩ := exists_bound_path (g := fun _ y => y) continuous_snd hx t
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

lemma integrableOn_of_le {K : IncreasingClock Ω} {ω : Ω} {f : ℝ → ℝ} (hf : Measurable f)
    {t : ℝ≥0} {C : ℝ} (hC : ∀ s ∈ Set.Ioc (0 : ℝ) t, |f s| ≤ C) :
    IntegrableOn f (Set.Ioc 0 (t : ℝ)) (K.path ω).measure := by
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => by simpa [Real.norm_eq_abs] using hC s hs

lemma toNNReal_le_of_mem {t : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) t) : s.toNNReal ≤ t := by
  rw [Real.toNNReal_le_iff_le_coe]; exact hs.2

def PLB (Φ : ℝ≥0 → ℝ) : Prop := ∀ t, ∃ C, ∀ s ≤ t, |Φ s| ≤ C

lemma PLB.add {Φ Ψ : ℝ≥0 → ℝ} (h1 : PLB Φ) (h2 : PLB Ψ) : PLB (fun s => Φ s + Ψ s) := by
  intro t; obtain ⟨C1, h1⟩ := h1 t; obtain ⟨C2, h2⟩ := h2 t
  exact ⟨C1 + C2, fun s hs => (abs_add_le _ _).trans (add_le_add (h1 s hs) (h2 s hs))⟩

lemma PLB.mul {Φ Ψ : ℝ≥0 → ℝ} (h1 : PLB Φ) (h2 : PLB Ψ) : PLB (fun s => Φ s * Ψ s) := by
  intro t; obtain ⟨C1, h1⟩ := h1 t; obtain ⟨C2, h2⟩ := h2 t
  refine ⟨C1 * C2, fun s hs => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h1 s hs) (h2 s hs) (abs_nonneg _) ((abs_nonneg _).trans (h1 s hs))

lemma PLB.of_le {Φ Ψ : ℝ≥0 → ℝ} (h : PLB Ψ) (hle : ∀ s, |Φ s| ≤ |Ψ s|) : PLB Φ := by
  intro t; obtain ⟨C, hC⟩ := h t; exact ⟨C, fun s hs => (hle s).trans (hC s hs)⟩

lemma PLB.const (a : ℝ) : PLB (fun _ => a) := fun _ => ⟨|a|, fun _ _ => le_rfl⟩

lemma PLB.of_cont {g : ℝ≥0 → ℝ → ℝ} (hg : Continuous (fun z : ℝ≥0 × ℝ => g z.1 z.2))
    {x : ℝ≥0 → ℝ} (hx : Continuous x) : PLB (fun s => g s (x s)) :=
  fun t => exists_bound_path hg hx t

lemma PLB.coef {g : ℝ → ℝ} (hg : LocallyBoundedCoefficient g) {x : ℝ≥0 → ℝ}
    (hx : Continuous x) : PLB (fun s => g (x s)) := by
  intro t
  obtain ⟨R, hR0, hR⟩ := exists_bound_path' hx t
  obtain ⟨K, hK⟩ := hg.2 R hR0
  exact ⟨K, fun s hs => hK _ (hR s hs)⟩

lemma intOn {K : IncreasingClock Ω} {ω : Ω} {Φ : ℝ≥0 → ℝ} (hm : Measurable Φ) (hb : PLB Φ)
    (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => Φ s.toNNReal) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure := by
  obtain ⟨C, hC⟩ := hb t
  exact integrableOn_of_le (hm.comp measurable_real_toNNReal)
    (fun s hs => hC _ (toNNReal_le_of_mem hs))

section SideBounds
variable (hc : Continuous c) (D : SideDerivatives c F) {x : ℝ≥0 → ℝ} (hx : Continuous x)
include hc hx

lemma PLB_glue {gp gm : ℝ≥0 → ℝ → ℝ} (hp : Continuous (fun z : ℝ≥0 × ℝ => gp z.1 z.2))
    (hm : Continuous (fun z : ℝ≥0 × ℝ => gm z.1 z.2)) (gz : ℝ≥0 → ℝ → ℝ)
    (hz : ∀ t y, |gz t y| ≤ |gp t y| + |gm t y|) :
    PLB (fun s => glue c gp gm gz s (x s)) := by
  intro t
  obtain ⟨C1, h1⟩ := PLB.of_cont hp hx t
  obtain ⟨C2, h2⟩ := PLB.of_cont hm hx t
  refine ⟨2 * (C1 + C2), fun s hs => ?_⟩
  have h3 := abs_glue_le (c := c) (gp := gp) (gm := gm) (gz := gz) s (x s)
  have h4 := hz s (x s)
  linarith [h1 s hs, h2 s hs]

lemma PLB_spaceAverage : PLB (fun s => D.spaceAverage s (x s)) := by
  rw [spaceAverage_eq]
  exact PLB_glue hc hx (continuous_hatP hc D.cont_xp) (continuous_hatM hc D.cont_xm) _
    (fun t y => by rw [abs_div, abs_two]; linarith [abs_add_le (hatP c D.fxPlus t y) (hatM c D.fxMinus t y), abs_nonneg (hatP c D.fxPlus t y), abs_nonneg (hatM c D.fxMinus t y)])

lemma PLB_timeAverage : PLB (fun s => D.timeAverage s (x s)) := by
  rw [timeAverage_eq]
  exact PLB_glue hc hx (continuous_hatP hc D.cont_tp) (continuous_hatM hc D.cont_tm) _
    (fun t y => by rw [abs_div, abs_two]; linarith [abs_add_le (hatP c D.ftPlus t y) (hatM c D.ftMinus t y), abs_nonneg (hatP c D.ftPlus t y), abs_nonneg (hatM c D.ftMinus t y)])

lemma PLB_secondOff : PLB (fun s => D.secondOff s (x s)) := by
  rw [secondOff_eq]
  exact PLB_glue hc hx (continuous_hatP hc D.cont_xxp) (continuous_hatM hc D.cont_xxm) _
    (fun t y => by simp only [abs_zero]; positivity)

lemma PLB_jumpOn : PLB (fun s => D.jumpOn s (x s)) := by
  rw [jumpOn_eq]
  have h := (PLB.of_cont (continuous_hatP hc D.cont_xp) hx).add
    ((PLB.of_cont (continuous_hatM hc D.cont_xm) hx).mul (PLB.const (-1)))
  refine h.of_le (fun s => ?_)
  simp only [glue]
  split_ifs <;> simp [sub_eq_add_neg]

end SideBounds

lemma meas_path {g : ℝ≥0 → ℝ → ℝ} (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2))
    {x : ℝ≥0 → ℝ} (hx : Continuous x) : Measurable (fun s : ℝ≥0 => g s (x s)) :=
  hg.comp (measurable_id.prodMk hx.measurable)

lemma meas_pathR {g : ℝ≥0 → ℝ → ℝ} (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2))
    {x : ℝ≥0 → ℝ} (hx : Continuous x) : Measurable (fun s : ℝ => g s.toNNReal (x s.toNNReal)) :=
  (meas_path hg hx).comp measurable_real_toNNReal

lemma intOnX {K : IncreasingClock Ω} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hx : Continuous (fun t => X t ω))
    (g : ℝ≥0 → ℝ → ℝ) (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2))
    (hb : PLB (fun s => g s (X s ω))) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => g s.toNNReal (X s.toNNReal ω)) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure :=
  intOn (meas_path hg hx) hb t

lemma setIntegral_congr_of_null {μ : Measure ℝ} {t : ℝ≥0} {w f g : ℝ → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hwi : IntegrableOn w (Set.Ioc 0 (t : ℝ)) μ)
    (h0 : ∫ s in Set.Ioc 0 (t : ℝ), w s ∂μ = 0) (hfg : ∀ s, w s = 0 → f s = g s) :
    ∫ s in Set.Ioc 0 (t : ℝ), f s ∂μ = ∫ s in Set.Ioc 0 (t : ℝ), g s ∂μ := by
  have h := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hw) hwi).mp h0
  exact integral_congr_ae (h.mono fun s hs => hfg s hs)

lemma zeroClock_value' : (zeroClock Ω).value = fun _ _ => 0 := by
  funext t ω; exact clockOf_value _ _ _ _ t ω

lemma clockAdd_value' (K₁ K₂ : IncreasingClock Ω) :
    (clockAdd K₁ K₂).value = fun t ω => K₁.value t ω + K₂.value t ω := by
  funext t ω; simp [clockAdd]

lemma zeroClock_measure (ω : Ω) : ((zeroClock Ω).path ω).measure = 0 := by
  have : (zeroClock Ω).path ω = StieltjesFunction.const ℝ 0 := by
    ext r; rfl
  rw [this, StieltjesFunction.measure_const]

lemma clockIntegral_zeroClock (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    clockIntegral (zeroClock Ω) H t ω = 0 := by
  simp [clockIntegral, zeroClock_measure]

lemma adapted_time {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} : Adapted ℱ (timeClock Ω).value :=
  fun t => by
    change Measurable[ℱ t] (fun _ : Ω => max (t : ℝ) 0)
    exact measurable_const

section IC
variable {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
  (hXc : ∀ ω, Continuous (fun t => X t ω)) (g : ℝ → ℝ) (hg : Measurable g)
  (hgb : ∀ ω, PLB (fun s => g (X s ω))) (hnn : ∀ x, 0 ≤ g x)
include hXc hg hgb hnn

lemma ic_int (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s : ℝ => g (X s.toNNReal ω))
    (Set.Ioc 0 (t : ℝ)) ((timeClock Ω).path ω).measure :=
  intOn (hg.comp (hXc ω).measurable) (hgb ω) t

lemma ic_value (t : ℝ≥0) (ω : Ω) : (intClock (timeClock Ω) (fun s ω => g (X s ω))).value t ω =
    clockIntegral (timeClock Ω) (fun s ω => g (X s ω)) t ω :=
  intClock_value (fun _ _ => hnn _) (ic_int hXc g hg hgb hnn ω) t

lemma ic_adapted (hXa : Adapted ℱ X) :
    Adapted ℱ (intClock (timeClock Ω) (fun s ω => g (X s ω))).value := by
  have h := adapted_clockIntegral (ℱ := ℱ) (K := timeClock Ω) adapted_time
    (isProgressive_comp hXc hXa (g := fun _ x => g x) (hg.comp measurable_snd))
  have e : (intClock (timeClock Ω) (fun s ω => g (X s ω))).value =
      clockIntegral (timeClock Ω) (fun s ω => g (X s ω)) :=
    funext fun t => funext fun ω => ic_value hXc g hg hgb hnn t ω
  rw [e]; exact h

lemma ic_integral {H : ℝ≥0 → Ω → ℝ} (hH : ∀ ω, Measurable (fun s : ℝ => H s.toNNReal ω))
    (t : ℝ≥0) (ω : Ω) :
    clockIntegral (intClock (timeClock Ω) (fun s ω => g (X s ω))) H t ω =
      clockIntegral (timeClock Ω) (fun s w => g (X s w) * H s w) t ω :=
  clockIntegral_intClock (fun _ _ => hnn _) (ic_int hXc g hg hgb hnn ω)
    ((hg.comp (hXc ω).measurable).comp measurable_real_toNNReal) (hH ω) t

lemma ic_integrable {H : ℝ≥0 → Ω → ℝ} (hH : ∀ ω, Measurable (fun s : ℝ => H s.toNNReal ω))
    (ω : Ω) (t : ℝ≥0)
    (h : IntegrableOn (fun s : ℝ => g (X s.toNNReal ω) * H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
      ((timeClock Ω).path ω).measure) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
      ((intClock (timeClock Ω) (fun s ω => g (X s ω))).path ω).measure :=
  (integrableOn_intClock_iff (fun _ _ => hnn _) (ic_int hXc g hg hgb hnn ω)
    ((hg.comp (hXc ω).measurable).comp measurable_real_toNNReal) (hH ω) t).mpr h

end IC

lemma ae_null_curve {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {X : ℝ≥0 → Ω → ℝ} (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X)
    (hc : Continuous c) (T : ℝ≥0)
    (hcontact : ∀ s : ℝ≥0, 0 < s → s ≤ T → P {ω | X s ω = c s} = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂((timeClock Ω).path ω).measure,
      ¬ (s ∈ Set.Ioc (0 : ℝ) T ∧ X s.toNNReal ω = c s.toNNReal) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  set ν := ((timeClock Ω).path ω₀).measure with hν
  have hνω : ∀ ω, ((timeClock Ω).path ω).measure = ν := fun ω => rfl
  simp only [hνω]
  set E : Set (Ω × ℝ) :=
    {p | p.2 ∈ Set.Ioc (0 : ℝ) T ∧ X p.2.toNNReal p.1 = c p.2.toNNReal} with hE
  have hu : Measurable (Function.uncurry
      fun (s : ℝ) (ω : Ω) => X s.toNNReal ω - c s.toNNReal) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ((hXc ω).comp continuous_real_toNNReal).sub (hc.comp continuous_real_toNNReal))
      (fun s => ((hXa s.toNNReal).mono (ℱ.le _) le_rfl).sub_const _)
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) T} :=
      measurable_snd measurableSet_Ioc
    have h2 : MeasurableSet {p : Ω × ℝ | X p.2.toNNReal p.1 - c p.2.toNNReal = 0} :=
      (hu.comp measurable_swap) (measurableSet_singleton 0)
    convert h1.inter h2 using 1
    ext p; simp [E, sub_eq_zero]
  have h0 : (P.prod ν) E = 0 := by
    rw [Measure.prod_apply_symm hEm]
    have hs0 : ∀ s, P ((fun ω => (ω, s)) ⁻¹' E) = 0 := by
      intro s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) T
      · have : (fun ω => (ω, s)) ⁻¹' E = {ω | X s.toNNReal ω = c s.toNNReal} := by
          ext ω; simp only [E, Set.mem_preimage, Set.mem_setOf_eq]
          exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        rw [this]; exact hcontact _ (Real.toNNReal_pos.mpr hs.1) (toNNReal_le_of_mem hs)
      · have : (fun ω => (ω, s)) ⁻¹' E = ∅ := by
          ext ω; simp only [E, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          exact fun h => absurd h hs
        rw [this, measure_empty]
    simp [hs0]
  have hae : ∀ᵐ p ∂(P.prod ν), p ∉ E := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with ω hω
  filter_upwards [hω] with s hs
  exact hs

lemma int_combo {μ : Measure ℝ} {A : Set ℝ} {f0 f1 f2 f3 : ℝ → ℝ} (i0 : IntegrableOn f0 A μ)
    (i1 : IntegrableOn f1 A μ) (i2 : IntegrableOn f2 A μ) (i3 : IntegrableOn f3 A μ) :
    ∫ s in A, (f0 s + (f1 s - f2 s) + (1 / 2 : ℝ) * f3 s) ∂μ =
      ∫ s in A, f0 s ∂μ + (∫ s in A, f1 s ∂μ - ∫ s in A, f2 s ∂μ) +
        (1 / 2 : ℝ) * ∫ s in A, f3 s ∂μ := by
  rw [integral_add (f := fun s => f0 s + (f1 s - f2 s)) (g := fun s => (1 / 2 : ℝ) * f3 s)
    (i0.add (i1.sub i2)) (i3.const_mul _),
    integral_add (f := f0) (g := fun s => f1 s - f2 s) i0 (i1.sub i2),
    integral_sub i1 i2, integral_const_mul]

theorem main {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [ℱ.IsRightContinuous]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X B : ℝ≥0 → Ω → ℝ) (S : ContinuousSemimartingale P ℱ X)
    (b σ : ℝ → ℝ) (hb : LocallyBoundedCoefficient b) (hσ : LocallyBoundedCoefficient σ)
    (hσnonneg : ∀ x, 0 ≤ σ x) (hSDE : SolvesSDE P ℱ X B b σ)
    (c : ℝ≥0 → ℝ) (hc : RegularCurve c)
    (F : ℝ≥0 → ℝ → ℝ) (D : SideDerivatives c F)
    (T : ℝ≥0) (hcontact : ∀ s : ℝ≥0, 0 < s → s ≤ T → P {ω | X s ω = c s} = 0) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X S.bracket c L ∧
      HasMartingaleIntegral P ℱ B (timeClock Ω) (fun s ω => D.noiseOff σ s (X s ω)) J ∧
      ClockIntegrable P (timeClock Ω) (fun s ω => D.generatorOff b σ s (X s ω)) ∧
      ClockIntegrable P L (fun s ω => D.jumpOn s (X s ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.generatorOff b σ s (X s w)) t ω +
          J t ω + (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) := by
  obtain ⟨hB, hXa, hXc, -, M, hMint, hXeq⟩ := hSDE
  have hcc : Continuous c := hc.1
  have hb1 := hb.1
  have hσ1 := hσ.1

  have mSA := measurable_spaceAverage hcc D
  have mTA := measurable_timeAverage hcc D
  have mSO := measurable_secondOff hcc D
  have mJO := measurable_jumpOn hcc D
  have mbp : Measurable (fun x => max (b x) 0) := hb1.max measurable_const
  have mbn : Measurable (fun x => max (-b x) 0) := hb1.neg.max measurable_const
  have ms2 : Measurable (fun x => σ x ^ 2) := hσ1.pow_const 2
  have mInd : Measurable (fun z : ℝ≥0 × ℝ => if z.2 = c z.1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd (hcc.measurable.comp measurable_fst))
      measurable_const measurable_const
  have mN : Measurable (fun z : ℝ≥0 × ℝ => D.noiseOff σ z.1 z.2) := by
    unfold SideDerivatives.noiseOff
    exact Measurable.ite (measurableSet_eq_fun measurable_snd (hcc.measurable.comp measurable_fst))
      measurable_const (mSA.mul (hσ1.comp measurable_snd))
  have mG : Measurable (fun z : ℝ≥0 × ℝ => D.timeAverage z.1 z.2 + b z.2 * D.spaceAverage z.1 z.2
      + σ z.2 ^ 2 / 2 * D.secondOff z.1 z.2) :=
    (mTA.add ((hb1.comp measurable_snd).mul mSA)).add
      (((ms2.comp measurable_snd).div_const 2).mul mSO)
  have mGen : Measurable (fun z : ℝ≥0 × ℝ => D.generatorOff b σ z.1 z.2) := by
    unfold SideDerivatives.generatorOff
    exact Measurable.ite (measurableSet_eq_fun measurable_snd (hcc.measurable.comp measurable_fst))
      measurable_const mG

  have pb : ∀ ω, PLB (fun s => b (X s ω)) := fun ω => PLB.coef hb (hXc ω)
  have pσ : ∀ ω, PLB (fun s => σ (X s ω)) := fun ω => PLB.coef hσ (hXc ω)
  have pbp : ∀ ω, PLB (fun s => max (b (X s ω)) 0) := fun ω =>
    (pb ω).of_le (fun s => by
      rcases le_total 0 (b (X s ω)) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h]; simp)
  have pbn : ∀ ω, PLB (fun s => max (-b (X s ω)) 0) := fun ω =>
    (pb ω).of_le (fun s => by
      rcases le_total 0 (-b (X s ω)) with h | h
      · rw [max_eq_left h, abs_neg]
      · rw [max_eq_right h]; simp)
  have pσ2 : ∀ ω, PLB (fun s => σ (X s ω) ^ 2) := fun ω =>
    ((pσ ω).mul (pσ ω)).of_le (fun s => by rw [sq])
  have pSA : ∀ ω, PLB (fun s => D.spaceAverage s (X s ω)) := fun ω => PLB_spaceAverage hcc D (hXc ω)
  have pTA : ∀ ω, PLB (fun s => D.timeAverage s (X s ω)) := fun ω => PLB_timeAverage hcc D (hXc ω)
  have pSO : ∀ ω, PLB (fun s => D.secondOff s (X s ω)) := fun ω => PLB_secondOff hcc D (hXc ω)
  have pJO : ∀ ω, PLB (fun s => D.jumpOn s (X s ω)) := fun ω => PLB_jumpOn hcc D (hXc ω)
  have pN : ∀ ω, PLB (fun s => D.noiseOff σ s (X s ω)) := fun ω =>
    ((pSA ω).mul (pσ ω)).of_le (fun s => by
      unfold SideDerivatives.noiseOff; split_ifs <;> simp [abs_nonneg, mul_nonneg])
  have pG : ∀ ω, PLB (fun s => D.timeAverage s (X s ω) + b (X s ω) * D.spaceAverage s (X s ω)
      + σ (X s ω) ^ 2 / 2 * D.secondOff s (X s ω)) := fun ω =>
    ((pTA ω).add ((pb ω).mul (pSA ω))).add
      (((pσ2 ω).mul (PLB.const (1 / 2))).mul (pSO ω) |>.of_le (fun s => by
        rw [show σ (X s ω) ^ 2 / 2 = σ (X s ω) ^ 2 * (1 / 2) by ring]))
  have pGen : ∀ ω, PLB (fun s => D.generatorOff b σ s (X s ω)) := fun ω =>
    (pG ω).of_le (fun s => by
      unfold SideDerivatives.generatorOff; split_ifs <;> simp)

  have pnn1 : ∀ x, 0 ≤ max (b x) 0 := fun x => le_max_right _ _
  have pnn2 : ∀ x, 0 ≤ max (-b x) 0 := fun x => le_max_right _ _
  have pnn3 : ∀ x, 0 ≤ σ x ^ 2 := fun x => sq_nonneg _
  set Bp := intClock (timeClock Ω) (fun s ω => max (b (X s ω)) 0) with hBp
  set Bn := intClock (timeClock Ω) (fun s ω => max (-b (X s ω)) 0) with hBn
  set Qs := intClock (timeClock Ω) (fun s ω => σ (X s ω) ^ 2) with hQs
  set Ss := intClock (timeClock Ω) (fun s ω => σ (X s ω)) with hSs
  have vBp := ic_value hXc _ mbp pbp pnn1
  have vBn := ic_value hXc _ mbn pbn pnn2
  have vQs := ic_value hXc _ ms2 pσ2 pnn3
  have vSs := ic_value hXc _ hσ1 pσ hσnonneg
  have aBp : Adapted ℱ Bp.value := ic_adapted hXc _ mbp pbp pnn1 hXa
  have aBn : Adapted ℱ Bn.value := ic_adapted hXc _ mbn pbn pnn2 hXa
  have aQs : Adapted ℱ Qs.value := ic_adapted hXc _ ms2 pσ2 pnn3 hXa
  have aSs : Adapted ℱ Ss.value := ic_adapted hXc _ hσ1 pσ hσnonneg hXa

  have iX : ∀ (K : IncreasingClock Ω) ω (g : ℝ≥0 → ℝ → ℝ),
      Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2) → PLB (fun s => g s (X s ω)) → ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => g s.toNNReal (X s.toNNReal ω)) (Set.Ioc 0 (t : ℝ))
        (K.path ω).measure :=
    fun K ω g hg hpl t => intOnX (K := K) (hXc ω) g hg hpl t

  have hdecM : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + Bp.value t ω - Bn.value t ω := by
    filter_upwards [hXeq] with ω hω t
    rw [hω t, vBp, vBn]
    have i1 := iX (timeClock Ω) ω (fun _ x => max (b x) 0) (mbp.comp measurable_snd) (pbp ω) t
    have i2 := iX (timeClock Ω) ω (fun _ x => max (-b x) 0) (mbn.comp measurable_snd) (pbn ω) t
    have e : clockIntegral (timeClock Ω) (fun s w => b (X s w)) t ω =
        clockIntegral (timeClock Ω) (fun s w => max (b (X s w)) 0) t ω -
          clockIntegral (timeClock Ω) (fun s w => max (-b (X s w)) 0) t ω := by
      unfold clockIntegral
      rw [← integral_sub i1 i2]
      simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [e]; ring

  have hM : ContinuousLocalMartingale P ℱ M := hMint.2.2.2.2.1
  have hSM : ∀ᵐ ω ∂P, ∀ t, S.M t ω = M t ω := by
    have hN := clm_sub hcomplete S.martingale hM
    have hz := clm_fv_eq_zero hcomplete hN (A₁ := clockAdd Bp S.neg) (A₂ := clockAdd Bn S.pos)
      (by rw [clockAdd_value']; exact fun t => (aBp t).add (S.neg_adapted t))
      (by rw [clockAdd_value']; exact fun t => (aBn t).add (S.pos_adapted t))
      (by
        filter_upwards [hdecM, S.decomposition] with ω h1 h2 t
        rw [clockAdd_value', clockAdd_value']
        have := h1 t; have := h2 t
        linarith)
    filter_upwards [hz] with ω hω t
    have := hω t
    linarith

  have hMQ : HasBracket P ℱ M Qs := by
    refine ⟨hM, aQs, ?_⟩
    have h := hMint.2.2.2.2.2.2
    have e : (fun t ω => M t ω ^ 2 - Qs.value t ω) = fun t ω => M t ω ^ 2 -
        clockIntegral (timeClock Ω) (fun s w => (σ (X s w)) ^ 2) t ω := by
      funext t ω; rw [vQs]
    rw [e]; exact h

  have hQeq : ∀ᵐ ω ∂P, ∀ t, Qs.value t ω = S.bracket.value t ω := by
    have h1 : ContinuousLocalMartingale P ℱ (fun t ω => M t ω ^ 2 - S.bracket.value t ω) :=
      clm_congr hcomplete S.quadratic.2.2
        (fun t => ((hM.1 t).pow_const 2).sub (S.quadratic.2.1 t))
        (by filter_upwards [hSM] with ω hω t; rw [hω t])
    have h2 := clm_sub hcomplete h1 hMQ.2.2
    have hz := clm_fv_eq_zero hcomplete h2 (A₁ := Qs) (A₂ := S.bracket) aQs S.quadratic.2.1
      (Eventually.of_forall fun ω t => by ring)
    filter_upwards [hz] with ω hω t
    have := hω t
    linarith

  obtain ⟨L, J, hLT, hJc, hJst, hocc, hform⟩ :=
    curve_formula_strong hcomplete hXc hXa hMQ aBp aBn hdecM hc D

  have hLT' : HasCurveLocalTime P ℱ X S.bracket c L := by
    refine ⟨hLT.1, fun t => (hLT.2 t).congr_left (fun ε => ?_)⟩
    filter_upwards [hQeq] with ω hω
    show _ = _
    rw [(clockIntegral_congr_clock hω _ t).1]

  have mpath : ∀ (g : ℝ≥0 → ℝ → ℝ), Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2) → ∀ ω,
      Measurable (fun s : ℝ => g s.toNNReal (X s.toNNReal ω)) :=
    fun g hg ω => meas_pathR hg (hXc ω)
  have pW : ∀ ω, PLB (fun s => σ (X s ω) ^ 2 * (if X s ω = c s then 1 else 0)) := fun ω =>
    (pσ2 ω).of_le (fun s => by split_ifs <;> simp [abs_nonneg, sq_nonneg])
  have iW : ∀ ω (t : ℝ≥0), IntegrableOn (fun s : ℝ => σ (X s.toNNReal ω) ^ 2 *
      (if X s.toNNReal ω = c s.toNNReal then 1 else 0)) (Set.Ioc 0 (t : ℝ))
        ((timeClock Ω).path ω).measure := fun ω t =>
    iX (timeClock Ω) ω (fun s x => σ x ^ 2 * (if x = c s then 1 else 0))
      ((ms2.comp measurable_snd).mul mInd) (pW ω) t
  have hW0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫ s in Set.Ioc 0 (t : ℝ), σ (X s.toNNReal ω) ^ 2 *
      (if X s.toNNReal ω = c s.toNNReal then 1 else 0) ∂((timeClock Ω).path ω).measure = 0 := by
    filter_upwards [hocc] with ω hω t
    have h := hω t
    rw [ic_integral hXc _ ms2 pσ2 pnn3 (H := fun s w => if X s w = c s then 1 else 0)
      (mpath (fun s x => if x = c s then (1 : ℝ) else 0) mInd) t ω] at h
    exact h
  have hWnn : ∀ ω (s : ℝ), 0 ≤ σ (X s.toNNReal ω) ^ 2 *
      (if X s.toNNReal ω = c s.toNNReal then 1 else 0) := fun ω s =>
    mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
  have hσ0 : ∀ ω (s : ℝ), σ (X s.toNNReal ω) ^ 2 *
      (if X s.toNNReal ω = c s.toNNReal then 1 else 0) = 0 →
      X s.toNNReal ω = c s.toNNReal → σ (X s.toNNReal ω) = 0 := fun ω s h1 h2 => by
    rw [if_pos h2, mul_one] at h1; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1

  have hJ : ContinuousLocalMartingale P ℱ J := hJst.1.2.2.2.2.1
  have progN : IsProgressive ℱ (fun s ω => D.noiseOff σ s (X s ω)) :=
    isProgressive_comp hXc hXa (g := fun s x => D.noiseOff σ s x) mN
  have hBrack : HasMartingaleIntegral P ℱ B (timeClock Ω)
      (fun s ω => D.noiseOff σ s (X s ω)) J := by
    refine ⟨hMint.1, progN, Eventually.of_forall fun ω t =>
        iX (timeClock Ω) ω (fun s x => D.noiseOff σ s x) mN (pN ω) t,
      Eventually.of_forall fun ω t =>
        iX (timeClock Ω) ω (fun s x => D.noiseOff σ s x ^ 2) (mN.pow_const 2)
          (((pN ω).mul (pN ω)).of_le (fun s => by rw [sq])) t, hJ, ?_, ?_⟩
    ·
      have hcov := hJst.2 B Ss (zeroClock Ω) hMint.1.1 aSs
        (by rw [zeroClock_value']; exact fun t => measurable_const)
        (by
          have e : (fun t ω => M t ω * B t ω - (Ss.value t ω - (zeroClock Ω).value t ω)) =
              fun t ω => M t ω * B t ω - clockIntegral (timeClock Ω) (fun s w => σ (X s w)) t ω := by
            funext t ω; rw [vSs, zeroClock_value', sub_zero]
          rw [e]; exact hMint.2.2.2.2.2.1)
        (Eventually.of_forall fun ω t => ic_integrable hXc _ hσ1 pσ hσnonneg
          (H := fun s w => D.spaceAverage s (X s w)) (mpath (fun s x => D.spaceAverage s x) mSA) ω t
          (iX (timeClock Ω) ω (fun s x => σ x * D.spaceAverage s x)
            ((hσ1.comp measurable_snd).mul mSA) ((pσ ω).mul (pSA ω)) t))
        (Eventually.of_forall fun ω t =>
          iX (zeroClock Ω) ω (fun s x => D.spaceAverage s x) mSA (pSA ω) t)
      refine clm_congr hcomplete hcov
        (fun t => ((hJ.1 t).mul (hB.2.1 t)).sub
          (adapted_clockIntegral adapted_time progN t)) ?_
      filter_upwards [hW0] with ω hω t
      show _ = _
      rw [clockIntegral_zeroClock, sub_zero, ic_integral hXc _ hσ1 pσ hσnonneg
        (H := fun s w => D.spaceAverage s (X s w)) (mpath _ mSA) t ω]
      congr 1
      unfold clockIntegral
      refine setIntegral_congr_of_null (hWnn ω) (iW ω t) (hω t) (fun s hs => ?_)
      simp only [SideDerivatives.noiseOff]
      by_cases h : X s.toNNReal ω = c s.toNNReal
      · rw [if_pos h, hσ0 ω s hs h, zero_mul]
      · rw [if_neg h, mul_comm]
    ·
      have h := hJst.1.2.2.2.2.2.2
      refine clm_congr hcomplete h
        (fun t => ((hJ.1 t).pow_const 2).sub
          (adapted_clockIntegral adapted_time
            (isProgressive_comp hXc hXa (g := fun s x => D.noiseOff σ s x ^ 2)
              (mN.pow_const 2)) t)) ?_
      filter_upwards [hW0] with ω hω t
      show _ = _
      rw [ic_integral hXc _ ms2 pσ2 pnn3 (H := fun s w => D.spaceAverage s (X s w) ^ 2)
        (mpath (fun s x => D.spaceAverage s x ^ 2)
        (mSA.pow_const 2)) t ω]
      congr 1
      unfold clockIntegral
      refine setIntegral_congr_of_null (hWnn ω) (iW ω t) (hω t) (fun s hs => ?_)
      simp only [SideDerivatives.noiseOff]
      by_cases h : X s.toNNReal ω = c s.toNNReal
      · rw [if_pos h, hσ0 ω s hs h]; ring
      · rw [if_neg h]; ring

  have ciGen : ClockIntegrable P (timeClock Ω) (fun s ω => D.generatorOff b σ s (X s ω)) :=
    Eventually.of_forall fun ω t =>
      iX (timeClock Ω) ω (fun s x => D.generatorOff b σ s x) mGen (pGen ω) t
  have ciJ : ClockIntegrable P L (fun s ω => D.jumpOn s (X s ω)) :=
    Eventually.of_forall fun ω t => iX L ω (fun s x => D.jumpOn s x) mJO (pJO ω) t
  refine ⟨L, J, hLT', hBrack, ciGen, ciJ, ?_⟩

  have hT := ae_null_curve hXc hXa hcc T hcontact
  filter_upwards [hform, hT] with ω hf hn t ht
  rw [hf t]
  have i0 := iX (timeClock Ω) ω (fun s x => D.timeAverage s x) mTA (pTA ω) t
  have i1 := iX (timeClock Ω) ω (fun s x => max (b x) 0 * D.spaceAverage s x)
    ((mbp.comp measurable_snd).mul mSA) ((pbp ω).mul (pSA ω)) t
  have i2 := iX (timeClock Ω) ω (fun s x => max (-b x) 0 * D.spaceAverage s x)
    ((mbn.comp measurable_snd).mul mSA) ((pbn ω).mul (pSA ω)) t
  have i3 := iX (timeClock Ω) ω (fun s x => σ x ^ 2 * D.secondOff s x)
    ((ms2.comp measurable_snd).mul mSO) ((pσ2 ω).mul (pSO ω)) t
  have e1 := ic_integral hXc _ mbp pbp pnn1 (H := fun s w => D.spaceAverage s (X s w))
    (mpath (fun s x => D.spaceAverage s x) mSA) t ω
  have e2 := ic_integral hXc _ mbn pbn pnn2 (H := fun s w => D.spaceAverage s (X s w))
    (mpath (fun s x => D.spaceAverage s x) mSA) t ω
  have e3 := ic_integral hXc _ ms2 pσ2 pnn3 (H := fun s w => D.secondOff s (X s w))
    (mpath (fun s x => D.secondOff s x) mSO) t ω
  have hgen : clockIntegral (timeClock Ω) (fun s w => D.generatorOff b σ s (X s w)) t ω =
      clockIntegral (timeClock Ω) (fun s w => D.timeAverage s (X s w)) t ω +
      (clockIntegral Bp (fun s w => D.spaceAverage s (X s w)) t ω -
        clockIntegral Bn (fun s w => D.spaceAverage s (X s w)) t ω) +
      (1 / 2 : ℝ) * clockIntegral Qs (fun s w => D.secondOff s (X s w)) t ω := by
    rw [e1, e2, e3]
    unfold clockIntegral
    beta_reduce
    rw [← int_combo i0 i1 i2 i3]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hn] with s hs hst
    simp only [SideDerivatives.generatorOff]
    rw [if_neg (fun heq => hs ⟨⟨hst.1, hst.2.trans (by exact_mod_cast ht)⟩, heq⟩)]
    have hbx := max_zero_sub_max_neg_zero_eq_self (b (X s.toNNReal ω))
    first
      | linear_combination (D.spaceAverage s.toNNReal (X s.toNNReal ω)) * hbx
      | linear_combination (-D.spaceAverage s.toNNReal (X s.toNNReal ω)) * hbx
  rw [hgen]
  ring

theorem cfm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [ℱ.IsRightContinuous]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X : ℝ≥0 → Ω → ℝ) (S : ContinuousSemimartingale P ℱ X)
    (c : ℝ≥0 → ℝ) (hc : RegularCurve c)
    (F : ℝ≥0 → ℝ → ℝ) (D : SideDerivatives c F) :
    ∃ (L : IncreasingClock Ω) (I : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X S.bracket c L ∧
      HasSemimartingaleIntegral S (fun s ω => D.spaceAverage s (X s ω)) I ∧
      ClockIntegrable P (timeClock Ω) (fun s ω => D.timeAverage s (X s ω)) ∧
      ClockIntegrable P S.bracket (fun s ω => D.secondOff s (X s ω)) ∧
      ClockIntegrable P L (fun s ω => D.jumpOn s (X s ω)) ∧
      (∀ᵐ ω ∂P, ∀ t,
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.timeAverage s (X s w)) t ω +
          I t ω + (1 / 2 : ℝ) *
            clockIntegral S.bracket (fun s w => D.secondOff s (X s w)) t ω +
          (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) := by
  obtain ⟨L, J, hLT, -, hJst, -, hform⟩ := curve_formula_strong hcomplete S.continuous S.adapted
    S.quadratic S.pos_adapted S.neg_adapted S.decomposition hc D
  have hcc : Continuous c := hc.1
  have mSA := measurable_spaceAverage hcc D
  refine ⟨L, fun t ω => J t ω + clockIntegral S.pos (fun s w => D.spaceAverage s (X s w)) t ω -
      clockIntegral S.neg (fun s w => D.spaceAverage s (X s w)) t ω, hLT,
    ⟨Eventually.of_forall fun ω t => intOnX (K := S.pos) (S.continuous ω) (fun s x => D.spaceAverage s x)
        mSA (PLB_spaceAverage hcc D (S.continuous ω)) t,
     Eventually.of_forall fun ω t => intOnX (K := S.neg) (S.continuous ω) (fun s x => D.spaceAverage s x)
        mSA (PLB_spaceAverage hcc D (S.continuous ω)) t,
     J, hJst.1, Eventually.of_forall fun ω t => rfl⟩,
    Eventually.of_forall fun ω t => intOnX (K := timeClock Ω) (S.continuous ω)
        (fun s x => D.timeAverage s x) (measurable_timeAverage hcc D)
        (PLB_timeAverage hcc D (S.continuous ω)) t,
    Eventually.of_forall fun ω t => intOnX (K := S.bracket) (S.continuous ω)
        (fun s x => D.secondOff s x) (measurable_secondOff hcc D)
        (PLB_secondOff hcc D (S.continuous ω)) t,
    Eventually.of_forall fun ω t => intOnX (K := L) (S.continuous ω)
        (fun s x => D.jumpOn s x) (measurable_jumpOn hcc D)
        (PLB_jumpOn hcc D (S.continuous ω)) t, ?_⟩
  filter_upwards [hform] with ω h t
  rw [h t]; ring

end PeskirShiryaev.LocalTime.LT.MainAux

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [ℱ.IsRightContinuous]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (X B : ℝ≥0 → Ω → ℝ) (S : ContinuousSemimartingale P ℱ X)
    (b σ : ℝ → ℝ) (hb : LocallyBoundedCoefficient b) (hσ : LocallyBoundedCoefficient σ)
    (hσnonneg : ∀ x, 0 ≤ σ x) (hSDE : SolvesSDE P ℱ X B b σ)
    (c : ℝ≥0 → ℝ) (hc : RegularCurve c)
    (F : ℝ≥0 → ℝ → ℝ) (D : SideDerivatives c F)
    (T : ℝ≥0) (hcontact : ∀ s : ℝ≥0, 0 < s → s ≤ T → P {ω | X s ω = c s} = 0) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X S.bracket c L ∧
      HasMartingaleIntegral P ℱ B (timeClock Ω) (fun s ω => D.noiseOff σ s (X s ω)) J ∧
      ClockIntegrable P (timeClock Ω) (fun s ω => D.generatorOff b σ s (X s ω)) ∧
      ClockIntegrable P L (fun s ω => D.jumpOn s (X s ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.generatorOff b σ s (X s w)) t ω +
          J t ω + (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) :=
  PeskirShiryaev.LocalTime.LT.MainAux.main P ℱ hcomplete X B S b σ hb hσ hσnonneg hSDE c hc F D T hcontact
