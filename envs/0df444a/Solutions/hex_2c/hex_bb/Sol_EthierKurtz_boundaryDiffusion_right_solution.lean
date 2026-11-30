-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusion_right_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:09:06.289796+00:00
-- url     : https://prove2.me/submissions/c2a89e61-aafa-4ce0-af02-fe4c8e037089

import Theorems.hex_86.hex_dd.Thm_EthierKurtz_boundaryDiffusion_homog_ivp
import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace EKAux

open EthierKurtz

/-- the open real interior -/
def JJ (r₀ r₁ : EReal) : Set ℝ := {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁}

/-- one-sided endpoint filter -/
noncomputable def FF (r₀ r₁ e : EReal) : Filter ℝ :=
  Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e)

instance FF_countablyGenerated (r₀ r₁ e : EReal) : (FF r₀ r₁ e).IsCountablyGenerated := by
  unfold FF; infer_instance

lemma isOpen_JJ (r₀ r₁ : EReal) : IsOpen (JJ r₀ r₁) :=
  (isOpen_Ioo (a := r₀) (b := r₁)).preimage continuous_coe_real_ereal

lemma JJ_mem_FF (r₀ r₁ e : EReal) : JJ r₀ r₁ ∈ FF r₀ r₁ e :=
  Filter.preimage_mem_comap self_mem_nhdsWithin

lemma uIcc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.uIcc x y ⊆ JJ r₀ r₁ := by
  intro z hz
  rcases Set.mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hx.2⟩

lemma Icc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.Icc x y ⊆ JJ r₀ r₁ :=
  Set.Icc_subset_uIcc.trans (uIcc_subset_JJ hx hy)

lemma mem_JJ_of_between {r₀ r₁ : EReal} {x y z : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    (h1 : x ≤ z) (h2 : z ≤ y) : z ∈ JJ r₀ r₁ := Icc_subset_JJ hx hy ⟨h1, h2⟩

lemma JJ_mem_nhds {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) : JJ r₀ r₁ ∈ 𝓝 x :=
  (isOpen_JJ r₀ r₁).mem_nhds hx

lemma mem_Icc_of_JJ {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    (x : EReal) ∈ Set.Icc r₀ r₁ := ⟨hx.1.le, hx.2.le⟩

lemma R_apply_of_mem {r₀ r₁ : EReal} (f : C(Set.Icc r₀ r₁, ℝ)) {x : ℝ}
    (hx : (x : EReal) ∈ Set.Icc r₀ r₁) :
    intervalRealRestriction f x = f ⟨x, hx⟩ := by
  unfold intervalRealRestriction; rw [dif_pos hx]

lemma R_add {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f + g) = intervalRealRestriction f + intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.add_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_sub {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f - g) = intervalRealRestriction f - intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.sub_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_smul {r₀ r₁ : EReal} (c : ℝ) (f : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (c • f) = c • intervalRealRestriction f := by
  funext x; simp only [intervalRealRestriction, Pi.smul_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; simp

lemma R_zero {r₀ r₁ : EReal} :
    intervalRealRestriction (0 : C(Set.Icc r₀ r₁, ℝ)) = 0 := by
  funext x; simp only [intervalRealRestriction]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; rfl

/-- Unfolded membership. -/
lemma mem_iff (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ) (q : Fin 2 → ℝ)
    (f g : C(Set.Icc r₀ r₁, ℝ)) :
    (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ↔
      (ContDiffOn ℝ 2 (intervalRealRestriction f) (JJ r₀ r₁) ∧
        (∀ x ∈ JJ r₀ r₁, intervalRealRestriction g x =
          (a x / 2) * deriv (deriv (intervalRealRestriction f)) x +
            b x * deriv (intervalRealRestriction f) x) ∧
        ∀ i : Fin 2,
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 = ∞ →
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 0)) ∧
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞ → ∃ L H : ℝ,
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 H) ∧
            Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) *
                deriv (intervalRealRestriction f) x)
              (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 L) ∧
            q i * H = (if i = 0 then 1 else -1) * (1 - q i) * L)) := Iff.rfl

/-- The restriction of a continuous function tends to its value at a point along the
one-sided filter. -/
lemma tendsto_R {r₀ r₁ : EReal} (h : C(Set.Icc r₀ r₁, ℝ)) (x : Set.Icc r₀ r₁) :
    Tendsto (intervalRealRestriction h) (FF r₀ r₁ x.1) (𝓝 (h x)) := by
  have hJ : JJ r₀ r₁ ∈ FF r₀ r₁ x.1 := JJ_mem_FF r₀ r₁ x.1
  -- the map y ↦ ⟨y, _⟩ into Icc
  let ι : ℝ → Set.Icc r₀ r₁ := fun y =>
    if hy : (y : EReal) ∈ Set.Icc r₀ r₁ then ⟨y, hy⟩ else x
  have hι : Tendsto ι (FF r₀ r₁ x.1) (𝓝 x) := by
    rw [nhds_subtype, tendsto_comap_iff]
    have h1 : Tendsto (fun y : ℝ => (y : EReal)) (FF r₀ r₁ x.1) (𝓝 x.1) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hJ] with y hy
    simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  refine ((h.continuous.tendsto x).comp hι).congr' ?_
  filter_upwards [hJ] with y hy
  simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  rw [R_apply_of_mem h (mem_Icc_of_JJ hy)]

lemma FF_neBot {r₀ r₁ : EReal} (hends : r₀ < r₁) (x : Set.Icc r₀ r₁) :
    (FF r₀ r₁ x.1).NeBot := by
  have h1 : (𝓝[Set.Ioo r₀ r₁] x.1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hends.ne]
    exact x.2
  refine h1.comap_of_range_mem ?_
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro z hz
  induction z using EReal.rec with
  | bot => exact absurd hz.1 (not_lt_bot)
  | top => exact absurd hz.2 (not_top_lt)
  | coe t => exact ⟨t, rfl⟩

lemma FF_neBot' {r₀ r₁ : EReal} (hends : r₀ < r₁) (e : EReal) (he : e ∈ Set.Icc r₀ r₁) :
    (FF r₀ r₁ e).NeBot := FF_neBot hends ⟨e, he⟩

/-- right endpoint: eventually along the filter means on a final real interval -/
lemma eventually_FF_right {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₁, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  -- U open containing r₁: contains (c, r₁] for some c < r₁
  have : ∃ c, c < r₁ ∧ Set.Ioc c r₁ ⊆ U := by
    have hU' : U ∈ 𝓝 r₁ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ioc_subset_of_mem_nhds hU' ⟨r₀, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hc hends)
  refine ⟨x0, ⟨lt_of_le_of_lt (le_max_right _ _) hx0a, hx0b⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (x0 : EReal) < y := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨lt_trans (lt_of_le_of_lt (le_max_left _ _) hx0a) hy1', hy2.le⟩, ?_, hy2⟩
  exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hx0a) hy1'

/-- left endpoint version -/
lemma eventually_FF_left {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₀, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  have : ∃ c, r₀ < c ∧ Set.Ico r₀ c ⊆ U := by
    have hU' : U ∈ 𝓝 r₀ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ico_subset_of_mem_nhds hU' ⟨r₁, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min hc hends)
  refine ⟨x0, ⟨hx0a, lt_of_lt_of_le hx0b (min_le_right _ _)⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (y : EReal) < x0 := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨hy2.le, lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_left _ _))⟩, hy2, ?_⟩
  exact lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_right _ _))

/-- converse: a final real interval is eventually -/
lemma FF_right_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y) (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, P y := by
  have h1 : Set.Ioi (x0 : EReal) ∈ 𝓝 r₁ := isOpen_Ioi.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Ioi (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₁ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.2⟩

lemma FF_left_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y) (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, P y := by
  have h1 : Set.Iio (x0 : EReal) ∈ 𝓝 r₀ := isOpen_Iio.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Iio (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₀ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.1⟩

/-! ## Calculus on the interior -/

section Calc

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma contOn_ratio (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (fun y => 2 * b y / a y) (JJ r₀ r₁) :=
  (continuousOn_const.mul hb).div ha (fun x hx => (hpos x hx.1 hx.2).ne')

lemma hasDerivAt_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (boundaryDriftPrimitive a b r) (2 * b x / a x) x := by
  have hc := contOn_ratio ha hb hpos
  unfold boundaryDriftPrimitive
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hc.mono (uIcc_subset_JJ hr hx)).intervalIntegrable
  · exact hc.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx
  · exact hc.continuousAt (JJ_mem_nhds hx)

lemma continuousOn_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (boundaryDriftPrimitive a b r) (JJ r₀ r₁) :=
  fun x hx => (hasDerivAt_B hr ha hb hpos hx).continuousAt.continuousWithinAt

/-- the speed density m' = 2 e^B / a -/
noncomputable def mden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  2 * Real.exp (boundaryDriftPrimitive a b r x) / a x

/-- the scale density p' = e^{-B} -/
noncomputable def pden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-boundaryDriftPrimitive a b r x)

lemma mden_pos (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : 0 < mden a b r x :=
  div_pos (mul_pos two_pos (Real.exp_pos _)) (hpos x hx.1 hx.2)

lemma pden_pos {x : ℝ} : 0 < pden a b r x := Real.exp_pos _

lemma continuousOn_mden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (mden a b r) (JJ r₀ r₁) :=
  (continuousOn_const.mul (continuousOn_B hr ha hb hpos).rexp).div ha
    (fun x hx => (hpos x hx.1 hx.2).ne')

lemma continuousOn_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (pden a b r) (JJ r₀ r₁) :=
  (continuousOn_B hr ha hb hpos).neg.rexp

/-- Key identity: (e^B f')' = m' * Gf. -/
lemma hasDerivAt_scaleDeriv (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁))
    (hg : ∀ x ∈ JJ r₀ r₁, g x = (a x / 2) * deriv (deriv f) x + b x * deriv f x)
    {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv f y)
      (mden a b r x * g x) x := by
  have hB := hasDerivAt_B hr ha hb hpos hx
  have hf1 : ContDiffOn ℝ 1 (deriv f) (JJ r₀ r₁) :=
    hf.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have hd : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf1.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt
  have := (hB.exp).mul hd
  refine this.congr_deriv ?_
  have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
  rw [hg x hx, mden]
  field_simp
  ring

lemma hasDerivAt_f_of_contDiff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁)) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt

/-- f' = p' * (e^B f') -/
lemma deriv_eq_pden_mul {f : ℝ → ℝ} (x : ℝ) :
    deriv f x = pden a b r x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv f x) := by
  rw [pden, ← mul_assoc, ← Real.exp_add]; simp

end Calc


/-! ## Helpers on final intervals -/

section Helpers

/-- right final interval -/
def SR (r₁ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | x0 < y ∧ (y : EReal) < r₁}

lemma SR_subset {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SR r₁ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.2 hy.1), hy.2⟩

lemma SR_ordConnected (r₁ : EReal) (x0 : ℝ) : (SR r₁ x0).OrdConnected := by
  constructor
  intro y hy z hz w hw
  exact ⟨lt_of_lt_of_le hy.1 hw.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2) hz.2⟩

lemma exists_SR {r₁ : EReal} {x0 : ℝ} (h : (x0 : EReal) < r₁) : ∃ y, y ∈ SR r₁ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, EReal.coe_lt_coe_iff.1 h1, h2⟩

lemma SR_mono {r₁ : EReal} {x0 y : ℝ} (hy : y ∈ SR r₁ x0) : SR r₁ y ⊆ SR r₁ x0 :=
  fun _ hz => ⟨lt_trans hy.1 hz.1, hz.2⟩

lemma measurableSet_SR (r₁ : EReal) (x0 : ℝ) : MeasurableSet (SR r₁ x0) :=
  measurableSet_Ioi.inter (measurableSet_lt continuous_coe_real_ereal.measurable measurable_const)

lemma eventually_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, y ∈ SR r₁ x0 :=
  FF_right_of_interval x0 (fun _ h1 h2 => ⟨h1, h2⟩) hx0

lemma strictMonoOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 < φ' y) : StrictMonoOn φ S := by
  intro y1 hy1 y2 hy2 hlt
  have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
    (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
  have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
  rw [hcd] at h1
  have h2 : 0 < y2 - y1 := sub_pos.2 hlt
  have h3 := (div_pos_iff_of_pos_right h2).1 h1
  linarith

lemma monotoneOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 ≤ φ' y) : MonotoneOn φ S := by
  intro y1 hy1 y2 hy2 hle
  rcases hle.lt_or_eq with hlt | heq
  · have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
    have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
    rw [hcd] at h1
    have h2 : 0 < y2 - y1 := sub_pos.2 hlt
    have h3 := (div_nonneg_iff.1 h1)
    rcases h3 with ⟨h4, _⟩ | ⟨_, h5⟩
    · linarith
    · linarith
  · rw [heq]

lemma strictAntiOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, φ' y < 0) : StrictAntiOn φ S := by
  have := strictMonoOn_of_hasDeriv hS (φ := fun y => -φ y) (φ' := fun y => -φ' y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hp y hy])
  intro y1 hy1 y2 hy2 hlt
  have := this hy1 hy2 hlt
  simp only at this
  linarith

/-- Fatou bound for the improper integral over a right final interval. -/
lemma lintegral_SR_le {r₀ r₁ : EReal} (hends : r₀ < r₁) {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {K : ℝ}
    (hK : ∀ y ∈ SR r₁ x0, ∫ z in x0..y, φ z ≤ K) (hnn : ∀ y ∈ SR r₁ x0, 0 ≤ φ y) :
    ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z) ≤ ENNReal.ofReal K := by
  have := FF_neBot' hends r₁ ⟨hends.le, le_rfl⟩
  have hmeasS := measurableSet_SR r₁ x0
  set f : ℝ → ℝ → ℝ≥0∞ := fun y => (Ioc x0 y ∩ SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z))
    with hf
  have h1 : ∀ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z ≤
      liminf (fun y => f y z) (FF r₀ r₁ r₁) := by
    intro z
    by_cases hz : z ∈ SR r₁ x0
    · rw [indicator_of_mem hz]
      have : ∀ᶠ y in FF r₀ r₁ r₁, f y z = ENNReal.ofReal (φ z) := by
        filter_upwards [eventually_SR (r₀ := r₀) hz.2] with y hy
        simp only [hf]
        rw [Set.indicator_of_mem (show z ∈ Ioc x0 y ∩ SR r₁ x0 from ⟨⟨hz.1, hy.1.le⟩, hz⟩)]
      rw [liminf_congr this, liminf_const]
    · rw [indicator_of_notMem hz]; exact zero_le
  have h2 : ∀ᶠ y in FF r₀ r₁ r₁, ∫⁻ z, f y z ≤ ENNReal.ofReal K := by
    filter_upwards [eventually_SR (r₀ := r₀) hx0.2] with y hy
    have hset : Ioc x0 y ∩ SR r₁ x0 = Ioc x0 y := by
      ext z; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, h.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h.2) hy.2⟩
    simp only [hf]
    rw [hset, lintegral_indicator measurableSet_Ioc]
    have hsub : Icc x0 y ⊆ JJ r₀ r₁ := Icc_subset_JJ hx0 (SR_subset hx0 hy)
    have hint : IntegrableOn φ (Ioc x0 y) :=
      ((hφ.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
    · rw [← intervalIntegral.integral_of_le hy.1.le]; exact ENNReal.ofReal_le_ofReal (hK y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hnn z ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩
  have hmeas : ∀ y, AEMeasurable (f y) := by
    intro y
    have hm2 : MeasurableSet (Ioc x0 y ∩ SR r₁ x0) := measurableSet_Ioc.inter hmeasS
    refine (aemeasurable_indicator_iff hm2).2 ?_
    exact ((hφ.mono ((inter_subset_right).trans (SR_subset hx0))).aemeasurable hm2).ennreal_ofReal
  calc ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z)
      = ∫⁻ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z :=
        (lintegral_indicator hmeasS _).symm
    _ ≤ ∫⁻ z, liminf (fun y => f y z) (FF r₀ r₁ r₁) := lintegral_mono h1
    _ ≤ liminf (fun y => ∫⁻ z, f y z) (FF r₀ r₁ r₁) := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal K := liminf_le_of_frequently_le' h2.frequently

/-- finite lintegral of a continuous function over a compact subinterval of the interior -/
lemma lintegral_Icc_lt_top {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) :
    ∫⁻ z in Icc x y, ENNReal.ofReal (φ z) < ∞ :=
  ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).lintegral_lt_top

lemma hasDerivAt_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c x : ℝ} (hc : c ∈ JJ r₀ r₁) (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun z => ∫ w in c..z, φ w) (φ x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hφ.mono (uIcc_subset_JJ hc hx)).intervalIntegrable)
    (hφ.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx)
    (hφ.continuousAt (JJ_mem_nhds hx))

lemma continuousOn_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c : ℝ} (hc : c ∈ JJ r₀ r₁) :
    ContinuousOn (fun z => ∫ w in c..z, φ w) (JJ r₀ r₁) :=
  fun _ hx => (hasDerivAt_primitive hφ hc hx).continuousAt.continuousWithinAt

lemma intervalIntegrable_JJ {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) : IntervalIntegrable φ volume x y :=
  (hφ.mono (uIcc_subset_JJ hx hy)).intervalIntegrable

end Helpers

/-! ## Integral representation of interior solutions -/

section Rep

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- scale primitive -/
noncomputable def Pfun (a b : ℝ → ℝ) (r y : ℝ) : ℝ := ∫ z in r..y, pden a b r z

/-- inner speed integral of `G` -/
noncomputable def Ifun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ w in r..y, mden a b r w * G w

/-- double integral -/
noncomputable def Kfun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in r..y, pden a b r z * Ifun a b r G z

lemma contOn_G (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x) :
    ContinuousOn G (JJ r₀ r₁) := by
  have h1 : ContDiffOn ℝ 1 (deriv F) (JJ r₀ r₁) := hF.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have h2 : ContDiffOn ℝ 0 (deriv (deriv F)) (JJ r₀ r₁) :=
    h1.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have : ContinuousOn (fun x => (a x / 2) * deriv (deriv F) x + b x * deriv F x) (JJ r₀ r₁) :=
    ((ha.div_const 2).mul h2.continuousOn).add (hb.mul h1.continuousOn)
  exact this.congr hG

lemma hasDerivAt_Pfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Pfun a b r) (pden a b r y) y :=
  hasDerivAt_primitive (continuousOn_pden hr ha hb hpos) hr hy

lemma continuousOn_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) : ContinuousOn (Ifun a b r G) (JJ r₀ r₁) :=
  continuousOn_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr

lemma hasDerivAt_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Ifun a b r G) (mden a b r y * G y) y :=
  hasDerivAt_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr hy

lemma hasDerivAt_Kfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Kfun a b r G) (pden a b r y * Ifun a b r G y) y :=
  hasDerivAt_primitive ((continuousOn_pden hr ha hb hpos).mul
    (continuousOn_Ifun hr ha hb hpos hG)) hr hy

lemma hasDerivAt_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (pden a b r) (pden a b r y * (-(2 * b y / a y))) y := by
  have := ((hasDerivAt_B hr ha hb hpos hy).neg).exp
  unfold pden
  exact this

lemma pden_mul_mden {y : ℝ} (_hay : a y ≠ 0) : pden a b r y * mden a b r y = 2 / a y := by
  unfold pden mden
  rw [mul_div_assoc', mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  simp

/-- scale derivative representation -/
lemma D_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Real.exp (boundaryDriftPrimitive a b r y) * deriv F y =
      Real.exp (boundaryDriftPrimitive a b r r) * deriv F r + Ifun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv F y)
    (fun x hx => hasDerivAt_scaleDeriv hr ha hb hpos hF hG (uIcc_subset_JJ hr hy hx))
    (intervalIntegrable_JJ ((continuousOn_mden hr ha hb hpos).mul hGc) hr hy)
  unfold Ifun
  rw [this]; ring

lemma F_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    F y = F r + (Real.exp (boundaryDriftPrimitive a b r r) * deriv F r) * Pfun a b r y +
      Kfun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  set c := Real.exp (boundaryDriftPrimitive a b r r) * deriv F r
  have hp := continuousOn_pden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hderiv : ∀ x ∈ uIcc r y, HasDerivAt F (pden a b r x * c + pden a b r x * Ifun a b r G x) x := by
    intro x hx
    have hxJ := uIcc_subset_JJ hr hy hx
    have h1 := hasDerivAt_f_of_contDiff hF hxJ
    have h2 := deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := F) x
    rw [D_eq hr ha hb hpos hF hG hxJ] at h2
    rw [h2] at h1
    convert h1 using 1; ring
  have hint : IntervalIntegrable (fun x => pden a b r x * c + pden a b r x * Ifun a b r G x)
      volume r y :=
    intervalIntegrable_JJ ((hp.mul continuousOn_const).add (hp.mul hI)) hr hy
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsplit : (∫ x in r..y, (pden a b r x * c + pden a b r x * Ifun a b r G x)) =
      (∫ x in r..y, pden a b r x * c) + ∫ x in r..y, pden a b r x * Ifun a b r G x :=
    intervalIntegral.integral_add (intervalIntegrable_JJ (hp.mul continuousOn_const) hr hy)
      (intervalIntegrable_JJ (hp.mul hI) hr hy)
  rw [hsplit, intervalIntegral.integral_mul_const] at this
  unfold Pfun Kfun
  linarith

/-- converse: the representation formula implies the ODE -/
lemma rev (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hGc : ContinuousOn G (JJ r₀ r₁)) (α β : ℝ)
    (hF : ∀ y ∈ JJ r₀ r₁, F y = α + β * Pfun a b r y + Kfun a b r G y) :
    ContDiffOn ℝ 2 F (JJ r₀ r₁) ∧
      ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x := by
  set Φ : ℝ → ℝ := fun y => α + β * Pfun a b r y + Kfun a b r G y with hΦ
  set Ψ : ℝ → ℝ := fun y => pden a b r y * (β + Ifun a b r G y) with hΨ
  set Ψ' : ℝ → ℝ := fun y => pden a b r y * (-(2 * b y / a y)) * (β + Ifun a b r G y) +
    pden a b r y * (mden a b r y * G y) with hΨ'
  have hΦd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Φ (Ψ y) y := by
    intro y hy
    have := ((hasDerivAt_Pfun hr ha hb hpos hy).const_mul β).const_add α |>.add
      (hasDerivAt_Kfun hr ha hb hpos hGc hy)
    exact this.congr_deriv (by simp only [hΨ]; ring)
  have hΨd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Ψ (Ψ' y) y := by
    intro y hy
    have := (hasDerivAt_pden hr ha hb hpos hy).mul
      ((hasDerivAt_Ifun hr ha hb hpos hGc hy).const_add β)
    exact this
  have hFΦ : ∀ y ∈ JJ r₀ r₁, F =ᶠ[𝓝 y] Φ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hF z hz
  have hdF : ∀ y ∈ JJ r₀ r₁, deriv F y = Ψ y := fun y hy => by
    rw [(hFΦ y hy).deriv_eq]; exact (hΦd y hy).deriv
  have hdF' : ∀ y ∈ JJ r₀ r₁, deriv F =ᶠ[𝓝 y] Ψ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hdF z hz
  have hddF : ∀ y ∈ JJ r₀ r₁, deriv (deriv F) y = Ψ' y := fun y hy => by
    rw [(hdF' y hy).deriv_eq]; exact (hΨd y hy).deriv
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hΨ'c : ContinuousOn Ψ' (JJ r₀ r₁) := by
    refine ((hp.mul ((contOn_ratio ha hb hpos).neg)).mul (continuousOn_const.add hI)).add
      (hp.mul (hm.mul hGc))
  refine ⟨?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hFΦ y hy).differentiableAt_iff.2 (hΦd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hdF' y hy).differentiableAt_iff.2 (hΨd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΨ'c.congr hddF
  · intro x hx
    rw [hddF x hx, hdF x hx]
    have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
    have hpm := pden_mul_mden (b := b) (r := r) hax
    simp only [hΨ', hΨ]
    have : a x / 2 * (pden a b r x * (-(2 * b x / a x)) * (β + Ifun a b r G x) +
        pden a b r x * (mden a b r x * G x)) + b x * (pden a b r x * (β + Ifun a b r G x)) =
        a x / 2 * (pden a b r x * mden a b r x) * G x := by
      field_simp
      ring
    rw [this, hpm]
    field_simp

end Rep

/-! ## More helpers -/

section More

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- left initial interval -/
def SL (r₀ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | r₀ < (y : EReal) ∧ y < x0}

lemma SL_subset {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SL r₀ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨hy.1, lt_trans (EReal.coe_lt_coe_iff.2 hy.2) hx0.2⟩

lemma exists_SL {x0 : ℝ} (h : r₀ < (x0 : EReal)) : ∃ y, y ∈ SL r₀ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, h1, EReal.coe_lt_coe_iff.1 h2⟩

lemma eventually_SL {x0 : ℝ} (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, y ∈ SL r₀ x0 :=
  FF_left_of_interval x0 (fun _ h1 h2 => ⟨h2, h1⟩) hx0

lemma continuousOn_R (h : C(Icc r₀ r₁, ℝ)) :
    ContinuousOn (intervalRealRestriction h) (JJ r₀ r₁) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (JJ r₀ r₁).domRestrict (intervalRealRestriction h) =
      h ∘ (fun z : JJ r₀ r₁ => (⟨(z.1 : EReal), mem_Icc_of_JJ z.2⟩ : Icc r₀ r₁)) := by
    funext z
    exact R_apply_of_mem h (mem_Icc_of_JJ z.2)
  rw [this]
  exact h.continuous.comp ((continuous_coe_real_ereal.comp continuous_subtype_val).subtype_mk _)

lemma abs_R_sub_le (g1 g2 : C(Icc r₀ r₁, ℝ)) (y : ℝ) :
    |intervalRealRestriction g1 y - intervalRealRestriction g2 y| ≤ ‖g1 - g2‖ := by
  unfold intervalRealRestriction
  by_cases h : (y : EReal) ∈ Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]
    have := ContinuousMap.norm_coe_le_norm (g1 - g2) ⟨y, h⟩
    simpa [Real.norm_eq_abs] using this
  · rw [dif_neg h, dif_neg h]; simp

lemma tendsto_R_pt {h : ℕ → C(Icc r₀ r₁, ℝ)} {h0 : C(Icc r₀ r₁, ℝ)}
    (hh : Tendsto h atTop (𝓝 h0)) (y : ℝ) :
    Tendsto (fun n => intervalRealRestriction (h n) y) atTop
      (𝓝 (intervalRealRestriction h0 y)) := by
  unfold intervalRealRestriction
  by_cases hy : (y : EReal) ∈ Icc r₀ r₁
  · simp only [dif_pos hy]
    exact ((continuous_eval_const _).tendsto _).comp hh
  · simp only [dif_neg hy]; exact tendsto_const_nhds

lemma Ifun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Ifun a b r G1 y - Ifun a b r G2 y = Ifun a b r (fun w => G1 w - G2 w) y := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have := intervalIntegral.integral_sub (f := fun w => mden a b r w * G1 w)
    (g := fun w => mden a b r w * G2 w) (intervalIntegrable_JJ (hm.mul h1) hr hy)
    (intervalIntegrable_JJ (hm.mul h2) hr hy)
  rw [← this]
  congr 1; funext w; ring

lemma Kfun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Kfun a b r G1 y - Kfun a b r G2 y = Kfun a b r (fun w => G1 w - G2 w) y := by
  have hp := continuousOn_pden hr ha hb hpos
  have hI1 := continuousOn_Ifun hr ha hb hpos h1
  have hI2 := continuousOn_Ifun hr ha hb hpos h2
  unfold Kfun
  have := intervalIntegral.integral_sub (f := fun z => pden a b r z * Ifun a b r G1 z)
    (g := fun z => pden a b r z * Ifun a b r G2 z) (intervalIntegrable_JJ (hp.mul hI1) hr hy)
    (intervalIntegrable_JJ (hp.mul hI2) hr hy)
  rw [← this]
  refine intervalIntegral.integral_congr (fun z hz => ?_)
  rw [← mul_sub, Ifun_sub hr ha hb hpos h1 h2 (uIcc_subset_JJ hr hy hz)]

/-- uniform bound on the inner integral, weighted by the speed measure -/
lemma abs_Ifun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {H : ℝ → ℝ} (hH : ContinuousOn H (JJ r₀ r₁)) {ε : ℝ}
    (hε : ∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    |Ifun a b r H y| ≤ ε * |∫ w in r..y, mden a b r w| := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have key : ∀ u v : ℝ, u ≤ v → u ∈ JJ r₀ r₁ → v ∈ JJ r₀ r₁ →
      |∫ w in u..v, mden a b r w * H w| ≤ ε * ∫ w in u..v, mden a b r w := by
    intro u v huv hu hv
    calc |∫ w in u..v, mden a b r w * H w| ≤ ∫ w in u..v, |mden a b r w * H w| :=
          intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ w in u..v, ε * mden a b r w := by
          apply intervalIntegral.integral_mono_on huv
            (intervalIntegrable_JJ (hm.mul hH).abs hu hv)
            (intervalIntegrable_JJ (continuousOn_const.mul hm) hu hv)
          intro w hw
          have hwJ := mem_JJ_of_between hu hv hw.1 hw.2
          simp only [Pi.mul_apply]
          rw [abs_mul, abs_of_pos (mden_pos hpos hwJ), mul_comm]
          exact mul_le_mul_of_nonneg_right (hε w hwJ) (mden_pos hpos hwJ).le
      _ = ε * ∫ w in u..v, mden a b r w := intervalIntegral.integral_const_mul _ _
  rcases le_total r y with h | h
  · have := key r y h hr hy
    have hnn : 0 ≤ ∫ w in r..y, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hr hy hw.1 hw.2)).le)
    rwa [abs_of_nonneg hnn]
  · have := key y r h hy hr
    have hnn : 0 ≤ ∫ w in y..r, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hy hr hw.1 hw.2)).le)
    rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm y r, abs_neg,
      abs_of_nonneg hnn]
    exact this

/-- crude bound on the double integral -/
lemma abs_Kfun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → ℝ), ContinuousOn H (JJ r₀ r₁) →
      ∀ ε : ℝ, (∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) → |Kfun a b r H y| ≤ C * ε := by
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  obtain ⟨Mp, hMp⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hp.mono (uIcc_subset_JJ hr hy))
  obtain ⟨Mm, hMm⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hm.mono (uIcc_subset_JJ hr hy))
  have hMp0 : 0 ≤ Mp := le_trans (norm_nonneg _) (hMp r left_mem_uIcc)
  have hMm0 : 0 ≤ Mm := le_trans (norm_nonneg _) (hMm r left_mem_uIcc)
  refine ⟨Mp * Mm * |y - r| * |y - r|, by positivity, fun H hH ε hε => ?_⟩
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε r hr)
  have hI : ∀ z ∈ uIcc r y, |Ifun a b r H z| ≤ Mm * ε * |y - r| := by
    intro z hz
    unfold Ifun
    have h1 : ∀ w ∈ Ι r z, ‖mden a b r w * H w‖ ≤ Mm * ε := by
      intro w hw
      have hw' : w ∈ uIcc r y := uIcc_subset_uIcc left_mem_uIcc hz (uIoc_subset_uIcc hw)
      rw [norm_mul]
      exact mul_le_mul (hMm w hw') (by rw [Real.norm_eq_abs]; exact hε w (uIcc_subset_JJ hr hy hw'))
        (norm_nonneg _) hMm0
    have := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [Real.norm_eq_abs] at this
    refine le_trans this (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_sub_left_of_mem_uIcc hz
  unfold Kfun
  have h2 : ∀ z ∈ Ι r y, ‖pden a b r z * Ifun a b r H z‖ ≤ Mp * (Mm * ε * |y - r|) := by
    intro z hz
    have hz' := uIoc_subset_uIcc hz
    rw [norm_mul, Real.norm_eq_abs (Ifun a b r H z)]
    exact mul_le_mul (hMp z hz') (hI z hz') (abs_nonneg _) hMp0
  have := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [Real.norm_eq_abs] at this
  calc |∫ z in r..y, pden a b r z * Ifun a b r H z| ≤ Mp * (Mm * ε * |y - r|) * |y - r| := this
    _ = Mp * Mm * |y - r| * |y - r| * ε := by ring

end More

/-! ## Clamping and flat functions -/

section Flat

lemma coe_max' (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max

lemma coe_min' (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_min

/-- clamp an extended real into `[c, d]` and read it as a real -/
noncomputable def κ (c d : ℝ) (z : EReal) : ℝ := (max (c : EReal) (min (d : EReal) z)).toReal

lemma clamp_ne_bot (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (le_max_left _ _)

lemma clamp_ne_top (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (EReal.coe_ne_top (max c d))
  apply max_le
  · exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (EReal.coe_le_coe_iff.2 (le_max_right _ _))

lemma κ_coe (c d : ℝ) (z : EReal) :
    ((κ c d z : ℝ) : EReal) = max (c : EReal) (min (d : EReal) z) :=
  EReal.coe_toReal (clamp_ne_top c d z) (clamp_ne_bot c d z)

lemma κ_of_le {c d : ℝ} {z : EReal} (hz : z ≤ c) : κ c d z = c := by
  have : max (c : EReal) (min (d : EReal) z) = c :=
    max_eq_left (le_trans (min_le_right _ _) hz)
  unfold κ; rw [this]; rfl

lemma κ_of_ge {c d : ℝ} (hcd : c ≤ d) {z : EReal} (hz : (d : EReal) ≤ z) : κ c d z = d := by
  have : max (c : EReal) (min (d : EReal) z) = d := by
    rw [min_eq_left hz]; exact max_eq_right (EReal.coe_le_coe_iff.2 hcd)
  unfold κ; rw [this]; rfl

lemma κ_real (c d y : ℝ) : κ c d y = max c (min d y) := by
  have := κ_coe c d y
  have h2 : ((max c (min d y) : ℝ) : EReal) = max (c : EReal) (min (d : EReal) (y : EReal)) := by
    rw [coe_max', coe_min']
  exact EReal.coe_injective (this.trans h2.symm)

lemma κ_mem {c d : ℝ} (hcd : c ≤ d) (z : EReal) : κ c d z ∈ Icc c d := by
  refine ⟨?_, ?_⟩
  · rw [← EReal.coe_le_coe_iff, κ_coe]; exact le_max_left _ _
  · rw [← EReal.coe_le_coe_iff, κ_coe]
    exact max_le (EReal.coe_le_coe_iff.2 hcd) (min_le_left _ _)

lemma continuous_κ (c d : ℝ) : Continuous (κ c d) := by
  have h1 : Continuous fun z : EReal => max (c : EReal) (min (d : EReal) z) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact EReal.continuousOn_toReal.comp_continuous h1
    (fun z => by simp [clamp_ne_bot, clamp_ne_top])

/-- derivatives of a `C²` function vanish where it is constant on a left ray -/
lemma flat_left_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ} (h : ∀ y, y ≤ c → φ y = φ c)
    {y : ℝ} (hy : y ≤ c) : deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv φ) := hφ.iterate_deriv' 1 1
  have hc1 : Continuous (deriv φ) := hd1.continuous
  have hc2 : Continuous (deriv (deriv φ)) := hd1.continuous_deriv le_rfl
  have hlt : ∀ z, z < c → deriv φ z = 0 ∧ deriv (deriv φ) z = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 z] fun _ => φ c := by
      filter_upwards [Iio_mem_nhds hz] with w hw using h w hw.le
    have hd : ∀ w, w < c → deriv φ w = 0 := by
      intro w hw
      have hev' : φ =ᶠ[𝓝 w] fun _ => φ c := by
        filter_upwards [Iio_mem_nhds hw] with v hv using h v hv.le
      rw [hev'.deriv_eq]; simp
    refine ⟨hd z hz, ?_⟩
    have : deriv φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with w hw using hd w hw
    rw [this.deriv_eq]; simp
  rcases hy.lt_or_eq with hy | hy
  · exact hlt y hy
  · subst hy
    have e1 : ∀ᶠ z in 𝓝[<] y, deriv φ z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hlt z hz).1
    have e2 : ∀ᶠ z in 𝓝[<] y, deriv (deriv φ) z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hlt z hz).2
    refine ⟨tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e1)),
      tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e2))⟩

lemma flat_right_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {d : ℝ} (h : ∀ y, d ≤ y → φ y = φ d)
    {y : ℝ} (hy : d ≤ y) : deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv φ) := hφ.iterate_deriv' 1 1
  have hc1 : Continuous (deriv φ) := hd1.continuous
  have hc2 : Continuous (deriv (deriv φ)) := hd1.continuous_deriv le_rfl
  have hgt : ∀ z, d < z → deriv φ z = 0 ∧ deriv (deriv φ) z = 0 := by
    intro z hz
    have hd : ∀ w, d < w → deriv φ w = 0 := by
      intro w hw
      have hev' : φ =ᶠ[𝓝 w] fun _ => φ d := by
        filter_upwards [Ioi_mem_nhds hw] with v hv using h v hv.le
      rw [hev'.deriv_eq]; simp
    refine ⟨hd z hz, ?_⟩
    have : deriv φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw using hd w hw
    rw [this.deriv_eq]; simp
  rcases hy.lt_or_eq with hy | hy
  · exact hgt y hy
  · subst hy
    have e1 : ∀ᶠ z in 𝓝[>] d, deriv φ z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hgt z hz).1
    have e2 : ∀ᶠ z in 𝓝[>] d, deriv (deriv φ) z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hgt z hz).2
    refine ⟨tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e1)),
      tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e2))⟩

end Flat

section C2

/-- `C²` from explicit first and second derivatives on an open set -/
lemma contDiffOn_two_of_hasDeriv {I : Set ℝ} (hI : IsOpen I) {ψ v w : ℝ → ℝ}
    (h1 : ∀ t ∈ I, HasDerivAt ψ (v t) t) (h2 : ∀ t ∈ I, HasDerivAt v (w t) t)
    (hw : ContinuousOn w I) :
    ContDiffOn ℝ 2 ψ I ∧ (∀ t ∈ I, deriv ψ t = v t) ∧ (∀ t ∈ I, deriv (deriv ψ) t = w t) := by
  have hd1 : ∀ t ∈ I, deriv ψ t = v t := fun t ht => (h1 t ht).deriv
  have hev : ∀ t ∈ I, deriv ψ =ᶠ[𝓝 t] v := fun t ht => by
    filter_upwards [hI.mem_nhds ht] with z hz using hd1 z hz
  have hd2 : ∀ t ∈ I, deriv (deriv ψ) t = w t := fun t ht => by
    rw [(hev t ht).deriv_eq]; exact (h2 t ht).deriv
  refine ⟨?_, hd1, hd2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht => ((hev t ht).differentiableAt_iff.2 (h2 t ht).differentiableAt).differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hw.congr hd2

end C2

section Tests

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma tests_fst_right (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₁).1 =
      ∫⁻ z in SR r₁ r, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₁ (r : EReal) = r := min_eq_right hr.2.le
  have hmax : max r₁ (r : EReal) = r₁ := max_eq_left hr.2.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | (r : EReal) < (x : EReal) ∧ (x : EReal) < r₁} = SR r₁ r := by
    ext x; simp [SR, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma tests_snd_right (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₁).2 =
      ∫⁻ z in SR r₁ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₁ (r : EReal) = r := min_eq_right hr.2.le
  have hmax : max r₁ (r : EReal) = r₁ := max_eq_left hr.2.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | (r : EReal) < (x : EReal) ∧ (x : EReal) < r₁} = SR r₁ r := by
    ext x; simp [SR, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma tests_snd_left (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₀).2 =
      ∫⁻ z in SL r₀ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₀ (r : EReal) = r₀ := min_eq_left hr.1.le
  have hmax : max r₀ (r : EReal) = r := max_eq_right hr.1.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r} = SL r₀ r := by
    ext x; simp [SL, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma partial_le_lintegral {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {S : Set ℝ}
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) (hxy : x ≤ y) (hS : Ioc x y ⊆ S)
    (hnn : ∀ z ∈ Ioc x y, 0 ≤ φ z) :
    ENNReal.ofReal (∫ z in x..y, φ z) ≤ ∫⁻ z in S, ENNReal.ofReal (φ z) := by
  have hint : IntegrableOn φ (Ioc x y) :=
    ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hxy, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono hnn)]
  exact lintegral_mono_set hS

lemma reg_bound_right (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₁).2 < ∞) :
    ∃ M, ∀ y ∈ SR r₁ r, ∫ w in r..y, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SR hr.2
  have hx1J : x1 ∈ JJ r₀ r₁ := SR_subset hr hx1
  set c := Pfun a b r x1 with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hr hx1J)
      (fun _ _ => pden_pos) hx1.1
  set A := ∫ w in r..x1, mden a b r w
  set V := (diffusionBoundaryTests a b r r₁).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SR_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt y x1 with h | h
  · have : ∫ w in r..y, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hr hyJ) (intervalIntegrable_JJ hm hyJ hx1J)
      have : 0 ≤ ∫ w in y..x1, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hr hx1J) (intervalIntegrable_JJ hm hx1J hyJ)
    have hPge : ∀ z ∈ Icc x1 y, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hx1J hyJ hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hr hx1J) (intervalIntegrable_JJ hp hx1J hzJ)
      have h3 : 0 ≤ ∫ w in x1..z, pden a b r w :=
        intervalIntegral.integral_nonneg hz.1 (fun _ _ => pden_pos.le)
      have : c ≤ Pfun a b r z := by unfold Pfun at *; linarith
      exact le_trans this (le_abs_self _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in x1..y, mden a b r w ≤ ∫ w in x1..y, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hx1J hyJ)
        (intervalIntegrable_JJ hcont hx1J hyJ)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le
    have h2 : ∫ w in x1..y, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hx1J hyJ h.le
        (S := SR r₁ r) (fun z hz => ⟨lt_trans hx1.1 hz.1,
          lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hx1J hyJ hz.1.le hz.2)).le)
      rw [← tests_snd_right hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in x1..y, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith

lemma reg_bound_left (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₀).2 < ∞) :
    ∃ M, ∀ y ∈ SL r₀ r, ∫ w in y..r, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SL hr.1
  have hx1J : x1 ∈ JJ r₀ r₁ := SL_subset hr hx1
  set c := ∫ w in x1..r, pden a b r w with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hx1J hr)
      (fun _ _ => pden_pos) hx1.2
  set A := ∫ w in x1..r, mden a b r w
  set V := (diffusionBoundaryTests a b r r₀).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SL_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt x1 y with h | h
  · have : ∫ w in y..r, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hx1J hyJ) (intervalIntegrable_JJ hm hyJ hr)
      have : 0 ≤ ∫ w in x1..y, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hyJ hx1J) (intervalIntegrable_JJ hm hx1J hr)
    have hPge : ∀ z ∈ Icc y x1, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hyJ hx1J hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hzJ hx1J) (intervalIntegrable_JJ hp hx1J hr)
      have h3 : 0 ≤ ∫ w in z..x1, pden a b r w :=
        intervalIntegral.integral_nonneg hz.2 (fun _ _ => pden_pos.le)
      have : c ≤ -Pfun a b r z := by
        unfold Pfun
        rw [intervalIntegral.integral_symm, neg_neg]
        linarith
      exact le_trans this (neg_le_abs _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in y..x1, mden a b r w ≤ ∫ w in y..x1, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hyJ hx1J)
        (intervalIntegrable_JJ hcont hyJ hx1J)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le
    have h2 : ∫ w in y..x1, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hyJ hx1J h.le
        (S := SL r₀ r) (fun z hz => ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 hz.1.le),
          lt_of_le_of_lt hz.2 hx1.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hyJ hx1J hz.1.le hz.2)).le)
      rw [← tests_snd_left hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in y..x1, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith


/-- tail integrals of an integrable function vanish at the right endpoint -/
lemma tail_tendsto_zero {r₀ r₁ : EReal} {x0 : ℝ} {k : ℝ → ℝ}
    (hk : IntegrableOn k (SR r₁ x0)) (hx0 : (x0 : EReal) < r₁) :
    Tendsto (fun x => ∫ z in SR r₁ x, k z) (FF r₀ r₁ r₁) (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ z : ℝ, (0 : ℝ) := by simp
  rw [h0]
  have heq : ∀ x, ∫ z in SR r₁ x, k z = ∫ z, (SR r₁ x).indicator k z :=
    fun x => (integral_indicator (measurableSet_SR r₁ x)).symm
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence ((SR r₁ x0).indicator (fun z => |k z|))
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with x hx
    exact ((integrable_indicator_iff (measurableSet_SR r₁ x)).2
      (hk.mono_set (SR_mono hx))).aestronglyMeasurable
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with x hx
    refine ae_of_all _ (fun z => ?_)
    by_cases hz : z ∈ SR r₁ x
    · rw [indicator_of_mem hz, indicator_of_mem (SR_mono hx hz), Real.norm_eq_abs]
    · rw [indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) z
  · exact (integrable_indicator_iff (measurableSet_SR r₁ x0)).2 hk.abs
  · refine ae_of_all _ (fun z => ?_)
    apply tendsto_const_nhds.congr'
    by_cases hz : (z : EReal) < r₁
    · filter_upwards [eventually_SR (r₀ := r₀) hz] with x hx
      rw [indicator_of_notMem (fun h => lt_irrefl _ (lt_trans h.1 hx.1))]
    · filter_upwards [JJ_mem_FF r₀ r₁ r₁] with x _
      rw [indicator_of_notMem (fun h => hz h.2)]

/-- integrability from a finite lower integral -/
lemma integrableOn_of_lintegral {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {S : Set ℝ} (hS : S ⊆ JJ r₀ r₁) (hmeas : MeasurableSet S) (hnn : ∀ z ∈ S, 0 ≤ φ z)
    (hfin : ∫⁻ z in S, ENNReal.ofReal (φ z) < ∞) : IntegrableOn φ S := by
  refine ⟨(hφ.mono hS).aestronglyMeasurable hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hmeas).mono hnn)]
  exact hfin

/-- antitone bounded below on a right final interval: limit exists -/
lemma tendsto_of_antitoneOn_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) {f : ℝ → ℝ}
    (hf : AntitoneOn f (SR r₁ x0)) {m : ℝ} (hm : ∀ y ∈ SR r₁ x0, m ≤ f y) :
    Tendsto f (FF r₀ r₁ r₁) (𝓝 (sInf (f '' SR r₁ x0))) := by
  obtain ⟨y0, hy0⟩ := exists_SR hx0
  have hne : (f '' SR r₁ x0).Nonempty := ⟨f y0, y0, hy0, rfl⟩
  have hbdd : BddBelow (f '' SR r₁ x0) := ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hm y hy⟩
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with y hy
    exact lt_of_lt_of_le hc (csInf_le hbdd ⟨y, hy, rfl⟩)
  · obtain ⟨_, ⟨y1, hy1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [eventually_SR (r₀ := r₀) hy1.2] with y hy
    exact lt_of_le_of_lt (hf hy1 (SR_mono hy1 hy) hy.1.le) hlt

/-- monotone bounded above on a right final interval: limit exists -/
lemma tendsto_of_monotoneOn_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) {f : ℝ → ℝ}
    (hf : MonotoneOn f (SR r₁ x0)) {M : ℝ} (hM : ∀ y ∈ SR r₁ x0, f y ≤ M) :
    Tendsto f (FF r₀ r₁ r₁) (𝓝 (sSup (f '' SR r₁ x0))) := by
  obtain ⟨y0, hy0⟩ := exists_SR hx0
  have hne : (f '' SR r₁ x0).Nonempty := ⟨f y0, y0, hy0, rfl⟩
  have hbdd : BddAbove (f '' SR r₁ x0) := ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨_, ⟨y1, hy1, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [eventually_SR (r₀ := r₀) hy1.2] with y hy
    exact lt_of_lt_of_le hlt (hf hy1 (SR_mono hy1 hy) hy.1.le)
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with y hy
    exact lt_of_le_of_lt (le_csSup hbdd ⟨y, hy, rfl⟩) hc

end Tests

end EKAux


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace EKRight
open EthierKurtz EKAux

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- closed-at-left final interval -/
def TR (r₁ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | x0 ≤ y ∧ (y : EReal) < r₁}

lemma TR_ordConnected (r₁ : EReal) (x0 : ℝ) : (TR r₁ x0).OrdConnected := by
  constructor
  intro y hy z hz w hw
  exact ⟨le_trans hy.1 hw.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2) hz.2⟩

lemma TR_subset {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : TR r₁ x0 ⊆ JJ r₀ r₁ :=
  fun y hy => ⟨lt_of_lt_of_le hx0.1 (EReal.coe_le_coe_iff.2 hy.1), hy.2⟩

lemma SR_subset_TR {x0 : ℝ} : SR r₁ x0 ⊆ TR r₁ x0 := fun _ hy => ⟨hy.1.le, hy.2⟩

lemma isOpen_SR (r₁ : EReal) (x0 : ℝ) : IsOpen (SR r₁ x0) :=
  isOpen_Ioi.inter ((isOpen_Iio (a := r₁)).preimage continuous_coe_real_ereal)

/-- Part 1: the increasing solution -/
lemma phi_props (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {φ : ℝ → ℝ} (hC : ContDiffOn ℝ 2 φ (JJ r₀ r₁))
    (he : ∀ x ∈ JJ r₀ r₁, φ x = a x / 2 * deriv (deriv φ) x + b x * deriv φ x)
    (h1 : φ r = 1) (h0 : deriv φ r = 0) :
    (∀ y ∈ TR r₁ r, 1 ≤ φ y) ∧
    (∀ y ∈ TR r₁ r, 0 ≤ Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y) ∧
    StrictMonoOn (fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y) (TR r₁ r) ∧
    MonotoneOn φ (TR r₁ r) := by
  set D := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y with hD
  have hT := TR_subset (r₁ := r₁) hr
  have hTo := TR_ordConnected r₁ r
  have hrT : r ∈ TR r₁ r := ⟨le_rfl, hr.2⟩
  have hDd : ∀ y ∈ JJ r₀ r₁, HasDerivAt D (mden a b r y * φ y) y :=
    fun y hy => hasDerivAt_scaleDeriv hr ha hb hpos hC he hy
  have hφd : ∀ y ∈ JJ r₀ r₁, HasDerivAt φ (pden a b r y * D y) y := by
    intro y hy
    have := hasDerivAt_f_of_contDiff hC hy
    rwa [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := φ) y] at this
  have hD0 : D r = 0 := by simp [hD, h0]
  -- Q = φ * D is monotone
  have hQ : MonotoneOn (fun y => φ y * D y) (TR r₁ r) := by
    apply monotoneOn_of_hasDeriv hTo
      (φ' := fun y => pden a b r y * D y * D y + φ y * (mden a b r y * φ y))
    · intro y hy; exact (hφd y (hT hy)).mul (hDd y (hT hy))
    · intro y hy
      have hm := mden_pos (b := b) (r := r) hpos (hT hy)
      have hp : 0 < pden a b r y := pden_pos
      have : 0 ≤ pden a b r y * D y * D y := by
        rw [mul_assoc]; exact mul_nonneg hp.le (mul_self_nonneg _)
      nlinarith [mul_self_nonneg (φ y)]
  have hQnn : ∀ y ∈ TR r₁ r, 0 ≤ φ y * D y := by
    intro y hy
    have := hQ hrT hy hy.1
    simp only [hD0, mul_zero] at this
    exact this
  have hsq : MonotoneOn (fun y => φ y * φ y) (TR r₁ r) := by
    apply monotoneOn_of_hasDeriv hTo
      (φ' := fun y => pden a b r y * D y * φ y + φ y * (pden a b r y * D y))
    · intro y hy; exact (hφd y (hT hy)).mul (hφd y (hT hy))
    · intro y hy
      have := hQnn y hy
      have hp : 0 < pden a b r y := pden_pos
      nlinarith
  have hsq1 : ∀ y ∈ TR r₁ r, 1 ≤ φ y * φ y := by
    intro y hy
    have := hsq hrT hy hy.1
    simpa [h1] using this
  have hcont : ContinuousOn φ (JJ r₀ r₁) := hC.continuousOn
  have hφpos : ∀ y ∈ TR r₁ r, 0 < φ y := by
    intro y hy
    by_contra hneg
    push Not at hneg
    have hsub : Icc r y ⊆ JJ r₀ r₁ := Icc_subset_JJ hr (hT hy)
    have hivt := intermediate_value_Icc' hy.1 (hcont.mono hsub)
    obtain ⟨z, hz, hz0⟩ := hivt ⟨hneg, by rw [h1]; norm_num⟩
    have hzT : z ∈ TR r₁ r := ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩
    have := hsq1 z hzT
    rw [hz0] at this
    norm_num at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have h1' := hsq1 y hy
    have h2' := hφpos y hy
    nlinarith
  · intro y hy
    exact (mul_nonneg_iff_of_pos_left (hφpos y hy)).1 (hQnn y hy)
  · exact strictMonoOn_of_hasDeriv hTo (fun y hy => hDd y (hT hy))
      (fun y hy => mul_pos (mden_pos hpos (hT hy)) (hφpos y hy))
  · apply monotoneOn_of_hasDeriv hTo (fun y hy => hφd y (hT hy))
    intro y hy
    exact mul_nonneg pden_pos.le ((mul_nonneg_iff_of_pos_left (hφpos y hy)).1 (hQnn y hy))


lemma JJ_coe_eq (r₁ : EReal) (r : ℝ) : JJ (r : EReal) r₁ = SR r₁ r := by
  ext x; simp [JJ, SR, EReal.coe_lt_coe_iff]

/-- Part 2: the weight `p'/φ²` is integrable near `r₁`; tail integral facts -/
lemma k_facts (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {φ : ℝ → ℝ} (hC : ContDiffOn ℝ 2 φ (JJ r₀ r₁))
    (he : ∀ x ∈ JJ r₀ r₁, φ x = a x / 2 * deriv (deriv φ) x + b x * deriv φ x)
    (h0 : deriv φ r = 0)
    (hφ1 : ∀ y ∈ TR r₁ r, 1 ≤ φ y)
    (hDmono : StrictMonoOn (fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y)
      (TR r₁ r)) :
    IntegrableOn (fun z => pden a b r z / φ z ^ 2) (SR r₁ r) ∧
    (∀ x ∈ SR r₁ r, HasDerivAt (fun x => ∫ z in SR r₁ x, pden a b r z / φ z ^ 2)
      (-(pden a b r x / φ x ^ 2)) x) ∧
    (∀ x ∈ SR r₁ r, 0 < ∫ z in SR r₁ x, pden a b r z / φ z ^ 2) ∧
    (∀ x ∈ SR r₁ r, 0 ≤ ∫ z in SR r₁ x, pden a b r z / φ z ^ 2) := by
  set D := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y with hD
  set k : ℝ → ℝ := fun z => pden a b r z / φ z ^ 2 with hk
  have hT := TR_subset (r₁ := r₁) hr
  have hrT : r ∈ TR r₁ r := ⟨le_rfl, hr.2⟩
  have hp := continuousOn_pden hr ha hb hpos
  have hφc : ContinuousOn φ (JJ r₀ r₁) := hC.continuousOn
  have hkc : ContinuousOn k (TR r₁ r) := (hp.mono hT).div ((hφc.mono hT).pow 2)
    (fun y hy => by have := hφ1 y hy; positivity)
  have hkpos : ∀ z ∈ TR r₁ r, 0 < k z := fun z hz => by
    have := hφ1 z hz; have : 0 < pden a b r z := pden_pos; positivity
  have hφd : ∀ y ∈ JJ r₀ r₁, HasDerivAt φ (pden a b r y * D y) y := by
    intro y hy
    have := hasDerivAt_f_of_contDiff hC hy
    rwa [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := φ) y] at this
  have hD0 : D r = 0 := by simp [hD, h0]
  obtain ⟨y₁, hy₁⟩ := exists_SR hr.2
  have hy₁T : y₁ ∈ TR r₁ r := SR_subset_TR hy₁
  have hy₁J : y₁ ∈ JJ r₀ r₁ := hT hy₁T
  set κ := D y₁ with hκ
  have hκpos : 0 < κ := by
    have := hDmono hrT hy₁T hy₁.1; rw [hD0] at this; exact this
  set u : ℝ → ℝ := fun z => 1 + κ * (Pfun a b r z - Pfun a b r y₁) with hu
  have hTy : TR r₁ y₁ ⊆ TR r₁ r := fun z hz => ⟨le_trans hy₁T.1 hz.1, hz.2⟩
  have hu1 : ∀ z ∈ TR r₁ y₁, 1 ≤ u z := by
    intro z hz
    have hzJ := hT (hTy hz)
    have : Pfun a b r z - Pfun a b r y₁ = ∫ w in y₁..z, pden a b r w := by
      unfold Pfun
      rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_JJ hp hr hy₁J)
        (intervalIntegrable_JJ hp hy₁J hzJ)]
      ring
    have h2 : 0 ≤ ∫ w in y₁..z, pden a b r w :=
      intervalIntegral.integral_nonneg hz.1 (fun _ _ => pden_pos.le)
    simp only [hu]; rw [this]; nlinarith
  have hlow : ∀ z ∈ TR r₁ y₁, u z ≤ φ z := by
    have hmono : MonotoneOn (fun z => φ z - κ * Pfun a b r z) (TR r₁ y₁) := by
      apply monotoneOn_of_hasDeriv (TR_ordConnected r₁ y₁)
        (φ' := fun z => pden a b r z * D z - κ * pden a b r z)
      · intro z hz
        exact (hφd z (hT (hTy hz))).sub ((hasDerivAt_Pfun hr ha hb hpos (hT (hTy hz))).const_mul κ)
      · intro z hz
        have h1 : κ ≤ D z := hDmono.monotoneOn hy₁T (hTy hz) hz.1
        have h2 : 0 < pden a b r z := pden_pos
        nlinarith
    intro z hz
    have := hmono ⟨le_rfl, hy₁.2⟩ hz hz.1
    have h1 := hφ1 y₁ hy₁T
    simp only [hu]
    linarith
  -- antiderivative of p'/u²
  set Λ : ℝ → ℝ := fun z => -(κ * u z)⁻¹ with hΛ
  have hΛd : ∀ z ∈ TR r₁ y₁, HasDerivAt Λ (pden a b r z / u z ^ 2) z := by
    intro z hz
    have hzJ := hT (hTy hz)
    have hud : HasDerivAt (fun z => κ * u z) (κ * (κ * pden a b r z)) z := by
      have := ((((hasDerivAt_Pfun hr ha hb hpos hzJ).sub_const (Pfun a b r y₁)).const_mul κ).const_add 1).const_mul κ
      simpa [hu] using this
    have hne : κ * u z ≠ 0 := by have := hu1 z hz; positivity
    have := (hud.inv hne).neg
    refine this.congr_deriv ?_
    have := hu1 z hz
    field_simp
  have hbound : ∀ y ∈ SR r₁ y₁, ∫ z in y₁..y, k z ≤ 1 / κ := by
    intro y hy
    have hyT : y ∈ TR r₁ y₁ := SR_subset_TR hy
    have hsub : Icc y₁ y ⊆ TR r₁ y₁ := (TR_ordConnected r₁ y₁).out ⟨le_rfl, hy₁.2⟩ hyT
    have hcu : ContinuousOn (fun z => pden a b r z / u z ^ 2) (Icc y₁ y) :=
      fun z hz => by
        have hzJ := hT (hTy (hsub hz))
        have hPc : ContinuousAt (Pfun a b r) z := (hasDerivAt_Pfun hr ha hb hpos hzJ).continuousAt
        have hpc : ContinuousAt (pden a b r) z := hp.continuousAt (JJ_mem_nhds hzJ)
        have hne : u z ^ 2 ≠ 0 := by have := hu1 z (hsub hz); positivity
        exact (hpc.div ((continuousAt_const.add (continuousAt_const.mul
          (hPc.sub continuousAt_const))).pow 2) hne).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hΛd z (hsub (by rwa [uIcc_of_le hy.1.le] at hz)))
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.1.le]; exact hcu.integrableOn_Icc)
    have hmono : ∫ z in y₁..y, k z ≤ ∫ z in y₁..y, pden a b r z / u z ^ 2 := by
      apply intervalIntegral.integral_mono_on hy.1.le
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.1.le]
        exact (hkc.mono (hsub.trans hTy)).integrableOn_Icc
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.1.le]
        exact hcu.integrableOn_Icc
      · intro z hz
        have h1 := hu1 z (hsub hz)
        have h2 := hlow z (hsub hz)
        have hp0 : 0 < pden a b r z := pden_pos
        simp only [hk]
        apply div_le_div_of_nonneg_left hp0.le (by positivity)
        exact pow_le_pow_left₀ (by linarith) h2 2
    rw [hint] at hmono
    have hΛy : Λ y ≤ 0 := by
      have := hu1 y hyT
      simp only [hΛ]
      have : 0 < κ * u y := by positivity
      have := inv_pos.2 this
      linarith
    have hΛ1 : Λ y₁ = -(1 / κ) := by
      simp [hΛ, hu]
    linarith
  -- integrability on SR r₁ y₁ and on Icc r y₁
  have hkcJ : ContinuousOn k (JJ (r : EReal) r₁) := by
    rw [JJ_coe_eq]; exact hkc.mono SR_subset_TR
  have hy₁J' : y₁ ∈ JJ (r : EReal) r₁ := by rw [JJ_coe_eq]; exact hy₁
  have hfin1 := lintegral_SR_le hr.2 hy₁J' hkcJ hbound
    (fun z hz => (hkpos z (hTy (SR_subset_TR hz))).le)
  have hfin2 : ∫⁻ z in Icc r y₁, ENNReal.ofReal (k z) < ∞ :=
    ((hkc.mono ((TR_ordConnected r₁ r).out hrT hy₁T)).integrableOn_Icc).lintegral_lt_top
  have hsubS : SR r₁ r ⊆ Icc r y₁ ∪ SR r₁ y₁ := by
    intro z hz
    by_cases h : z ≤ y₁
    · exact Or.inl ⟨hz.1.le, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hz.2⟩
  have hfin : ∫⁻ z in SR r₁ r, ENNReal.ofReal (k z) < ∞ := by
    calc ∫⁻ z in SR r₁ r, ENNReal.ofReal (k z)
        ≤ ∫⁻ z in Icc r y₁ ∪ SR r₁ y₁, ENNReal.ofReal (k z) := lintegral_mono_set hsubS
      _ ≤ (∫⁻ z in Icc r y₁, ENNReal.ofReal (k z)) + ∫⁻ z in SR r₁ y₁, ENNReal.ofReal (k z) :=
          lintegral_union_le _ _ _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hfin2, lt_of_le_of_lt hfin1 ENNReal.ofReal_lt_top⟩
  have hkint : IntegrableOn k (SR r₁ r) := by
    have := integrableOn_of_lintegral hkcJ (S := SR r₁ r) (by rw [JJ_coe_eq])
      (measurableSet_SR r₁ r) (fun z hz => (hkpos z (SR_subset_TR hz)).le) hfin
    exact this
  -- splitting identity
  have hsplit : ∀ x ∈ TR r₁ r, ∫ z in SR r₁ x, k z = (∫ z in SR r₁ r, k z) - ∫ z in r..x, k z := by
    intro x hx
    have hU : SR r₁ r = Ioc r x ∪ SR r₁ x := by
      ext z; constructor
      · intro hz
        by_cases h : z ≤ x
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, hz.2⟩
      · rintro (hz | hz)
        · exact ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hx.2⟩
        · exact ⟨lt_of_le_of_lt hx.1 hz.1, hz.2⟩
    have hdisj : Disjoint (Ioc r x) (SR r₁ x) := by
      rw [Set.disjoint_left]; intro z h1 h2; exact absurd h2.1 (not_lt.2 h1.2)
    have := setIntegral_union hdisj (measurableSet_SR r₁ x)
      (hkint.mono_set (by rw [hU]; exact subset_union_left))
      (hkint.mono_set (by rw [hU]; exact subset_union_right))
    rw [← hU] at this
    rw [this, intervalIntegral.integral_of_le hx.1]
    ring
  refine ⟨hkint, ?_, ?_, ?_⟩
  · intro x hx
    have hxT := SR_subset_TR hx
    have hopen : IsOpen (SR r₁ r) := isOpen_SR r₁ r
    have hkcS : ContinuousOn k (SR r₁ r) := hkc.mono SR_subset_TR
    have hFTC : HasDerivAt (fun x => ∫ z in r..x, k z) (k x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le]
            exact (hkc.mono ((TR_ordConnected r₁ r).out hrT hxT)).integrableOn_Icc)
        (hkcS.stronglyMeasurableAtFilter hopen x hx)
        (hkcS.continuousAt (hopen.mem_nhds hx))
    have := (hasDerivAt_const x (∫ z in SR r₁ r, k z)).sub hFTC
    refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact hsplit z (SR_subset_TR hz)
  · intro x hx
    obtain ⟨y, hy⟩ := exists_SR hx.2
    have hyT : y ∈ TR r₁ r := ⟨le_trans hx.1.le hy.1.le, hy.2⟩
    have h1 := hsplit x (SR_subset_TR hx)
    have h2 := hsplit y hyT
    have hsub : Icc x y ⊆ TR r₁ r := (TR_ordConnected r₁ r).out (SR_subset_TR hx) hyT
    have hint : 0 < ∫ z in x..y, k z :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.1.le]
            exact (hkc.mono hsub).integrableOn_Icc)
        (fun z hz => hkpos z (hsub (Ioo_subset_Icc_self hz))) hy.1
    have hi1 : IntervalIntegrable k volume r x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le]
      exact (hkc.mono ((TR_ordConnected r₁ r).out hrT (SR_subset_TR hx))).integrableOn_Icc
    have hi2 : IntervalIntegrable k volume x y := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.1.le]
      exact (hkc.mono hsub).integrableOn_Icc
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ z in SR r₁ y, k z :=
      setIntegral_nonneg (measurableSet_SR r₁ y) (fun z hz => (hkpos z
        ⟨le_trans hyT.1 hz.1.le, hz.2⟩).le)
    linarith
  · intro x hx
    exact setIntegral_nonneg (measurableSet_SR r₁ x) (fun z hz => (hkpos z
        ⟨le_trans hx.1.le hz.1.le, hz.2⟩).le)

end EKRight

open EthierKurtz EKAux EKRight in
theorem solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q₁ : ℝ)
    (hq₁ : (diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
      q₁ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
      (∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ →
        ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) ∧
      (∃ x : ℝ, r₀ < (x : EReal) ∧ (x : EReal) < r₁ ∧ ψ x ≠ 0) ∧
      ∃ ℓ : ℝ,
        Tendsto ψ (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₁)) (𝓝 ℓ) ∧
        ((diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 = ∞ →
          ℓ = 0) ∧
        ((diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
          ∃ L : ℝ, Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x)
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₁)) (𝓝 L) ∧
            q₁ * ℓ = -1 * (1 - q₁) * L) := by
  have hrJ : r ∈ JJ r₀ r₁ := hr
  have ha' : ContinuousOn a (JJ r₀ r₁) := ha
  have hb' : ContinuousOn b (JJ r₀ r₁) := hb
  have hNe : (FF r₀ r₁ r₁).NeBot := FF_neBot' hends r₁ ⟨hends.le, le_rfl⟩
  obtain ⟨hivp, huniq⟩ := boundaryDiffusion_homog_ivp r₀ r₁ a b ha hb hpos
  obtain ⟨φ, hC, he', h1, h0⟩ := hivp r hr.1 hr.2 1 0
  have he : ∀ x ∈ JJ r₀ r₁, φ x = a x / 2 * deriv (deriv φ) x + b x * deriv φ x :=
    fun x hx => he' x hx.1 hx.2
  obtain ⟨hφ1, hDnn, hDmono, hφmono⟩ := phi_props hrJ ha' hb' hpos hC he h1 h0
  obtain ⟨hkint, hId, hIpos, hInn⟩ := k_facts hrJ ha' hb' hpos hC he h0 hφ1 hDmono
  set D := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv φ y with hD
  set k : ℝ → ℝ := fun z => pden a b r z / φ z ^ 2 with hk
  set I : ℝ → ℝ := fun x => ∫ z in SR r₁ x, k z with hI
  set S := SR r₁ r with hS
  have hT := TR_subset (r₁ := r₁) hrJ
  have hSJ : S ⊆ JJ r₀ r₁ := SR_subset hrJ
  have hSo : IsOpen S := isOpen_SR r₁ r
  have hrT : r ∈ TR r₁ r := ⟨le_rfl, hr.2⟩
  have hφpos : ∀ y ∈ TR r₁ r, 0 < φ y := fun y hy => lt_of_lt_of_le one_pos (hφ1 y hy)
  have hp := continuousOn_pden hrJ ha' hb' hpos
  have hm := continuousOn_mden hrJ ha' hb' hpos
  have hφd : ∀ y ∈ JJ r₀ r₁, HasDerivAt φ (pden a b r y * D y) y := by
    intro y hy
    have := hasDerivAt_f_of_contDiff hC hy
    rwa [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := φ) y] at this
  have hDd : ∀ y ∈ JJ r₀ r₁, HasDerivAt D (mden a b r y * φ y) y :=
    fun y hy => hasDerivAt_scaleDeriv hrJ ha' hb' hpos hC he hy
  have hD0 : D r = 0 := by simp [hD, h0]
  -- the second solution ψ = φ I on S
  set DψF : ℝ → ℝ := fun x => D x * I x - (φ x)⁻¹ with hDψF
  set ψ : ℝ → ℝ := fun x => φ x * I x with hψ
  have hψd : ∀ x ∈ S, HasDerivAt ψ (pden a b r x * DψF x) x := by
    intro x hx
    have hne : φ x ≠ 0 := (hφpos x (SR_subset_TR hx)).ne'
    refine ((hφd x (hSJ hx)).mul (hId x hx)).congr_deriv ?_
    simp only [hDψF, hk]
    field_simp
    ring
  have hDψd : ∀ x ∈ S, HasDerivAt DψF (mden a b r x * ψ x) x := by
    intro x hx
    have hne : φ x ≠ 0 := (hφpos x (SR_subset_TR hx)).ne'
    refine (((hDd x (hSJ hx)).mul (hId x hx)).sub ((hφd x (hSJ hx)).inv hne)).congr_deriv ?_
    simp only [hψ, hk]
    field_simp
    ring
  have hDψc : ContinuousOn DψF S := fun x hx => (hDψd x hx).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ S := fun x hx => (hψd x hx).continuousAt.continuousWithinAt
  have hvd : ∀ x ∈ S, HasDerivAt (fun x => pden a b r x * DψF x)
      (pden a b r x * (-(2 * b x / a x)) * DψF x + pden a b r x * (mden a b r x * ψ x)) x :=
    fun x hx => (hasDerivAt_pden hrJ ha' hb' hpos (hSJ hx)).mul (hDψd x hx)
  have hwc : ContinuousOn (fun x => pden a b r x * (-(2 * b x / a x)) * DψF x +
      pden a b r x * (mden a b r x * ψ x)) S :=
    (((hp.mono hSJ).mul ((contOn_ratio ha' hb' hpos).neg.mono hSJ)).mul hDψc).add
      ((hp.mono hSJ).mul ((hm.mono hSJ).mul hψc))
  obtain ⟨hψC, hψd1, hψd2⟩ := contDiffOn_two_of_hasDeriv hSo hψd hvd hwc
  have hψe : ∀ x ∈ S, ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x := by
    intro x hx
    rw [hψd2 x hx, hψd1 x hx]
    have hax : a x ≠ 0 := (hpos x (hSJ hx).1 (hSJ hx).2).ne'
    have hpm := pden_mul_mden (b := b) (r := r) hax
    have : a x / 2 * (pden a b r x * -(2 * b x / a x) * DψF x + pden a b r x *
        (mden a b r x * ψ x)) + b x * (pden a b r x * DψF x) =
        a x / 2 * (pden a b r x * mden a b r x) * ψ x := by
      field_simp; ring
    rw [this, hpm]; field_simp
  have hψD : ∀ x ∈ S, Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x = DψF x := by
    intro x hx
    rw [hψd1 x hx, pden, ← mul_assoc, ← Real.exp_add]; simp
  have hψpos : ∀ x ∈ S, 0 < ψ x := fun x hx =>
    mul_pos (hφpos x (SR_subset_TR hx)) (hIpos x hx)
  -- DψF ≤ 0
  have hDψle : ∀ x ∈ S, DψF x ≤ 0 := by
    intro x hx
    have hxT := SR_subset_TR hx
    set j : ℝ → ℝ := fun z => D z * k z with hj
    have hjd : ∀ z ∈ S, HasDerivAt (fun z => -(φ z)⁻¹) (j z) z := by
      intro z hz
      have hne : φ z ≠ 0 := (hφpos z (SR_subset_TR hz)).ne'
      refine ((hφd z (hSJ hz)).inv hne).neg.congr_deriv ?_
      simp only [hj, hk]; field_simp
    have hjc : ContinuousOn j (JJ (r : EReal) r₁) := by
      rw [JJ_coe_eq]
      have hDc : ContinuousOn D S := fun z hz => (hDd z (hSJ hz)).continuousAt.continuousWithinAt
      refine hDc.mul ?_
      exact (hp.mono hSJ).div ((hC.continuousOn.mono hSJ).pow 2)
        (fun z hz => by have := hφpos z (SR_subset_TR hz); positivity)
    have hjnn : ∀ z ∈ SR r₁ x, 0 ≤ j z := fun z hz => by
      have hzT : z ∈ TR r₁ r := ⟨le_trans hx.1.le hz.1.le, hz.2⟩
      have := hDnn z hzT
      have := hφpos z hzT
      have : 0 < pden a b r z := pden_pos
      simp only [hj, hk]; positivity
    have hbd : ∀ y ∈ SR r₁ x, ∫ z in x..y, j z ≤ (φ x)⁻¹ := by
      intro y hy
      have hsub : uIcc x y ⊆ S := by
        rw [uIcc_of_le hy.1.le]
        exact (SR_ordConnected r₁ r).out hx (SR_mono hx hy)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => hjd z (hsub hz))
        ((hjc.mono (by rw [JJ_coe_eq]; exact hsub)).intervalIntegrable)
      rw [this]
      have : 0 < (φ y)⁻¹ := inv_pos.2 (hφpos y (SR_subset_TR (SR_mono hx hy)))
      linarith
    have hxJ' : x ∈ JJ (r : EReal) r₁ := by rw [JJ_coe_eq]; exact hx
    have hlin := lintegral_SR_le hr.2 hxJ' hjc hbd hjnn
    have hjint : IntegrableOn j (SR r₁ x) :=
      integrableOn_of_lintegral hjc (by rw [JJ_coe_eq]; exact SR_mono hx)
        (measurableSet_SR r₁ x) hjnn (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)
    have hjle : ∫ z in SR r₁ x, j z ≤ (φ x)⁻¹ := by
      rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem (measurableSet_SR r₁ x)).mono hjnn)
        (hjint.aestronglyMeasurable)]
      exact ENNReal.toReal_le_of_le_ofReal (inv_pos.2 (hφpos x hxT)).le hlin
    have hDI : D x * I x ≤ ∫ z in SR r₁ x, j z := by
      simp only [hI]
      rw [← integral_const_mul]
      apply setIntegral_mono_on ((hkint.mono_set (SR_mono hx)).const_mul (D x)) hjint
        (measurableSet_SR r₁ x)
      intro z hz
      have hzT : z ∈ TR r₁ r := ⟨le_trans hx.1.le hz.1.le, hz.2⟩
      have h1 : D x ≤ D z := hDmono.monotoneOn hxT hzT hz.1.le
      have h2 : 0 ≤ k z := by
        have := hφpos z hzT; have : 0 < pden a b r z := pden_pos; simp only [hk]; positivity
      exact mul_le_mul_of_nonneg_right h1 h2
    simp only [hDψF]
    linarith
  have hψanti : AntitoneOn ψ S := by
    have := monotoneOn_of_hasDeriv (SR_ordConnected r₁ r) (φ := fun x => -ψ x)
      (φ' := fun x => -(pden a b r x * DψF x)) (fun x hx => (hψd x hx).neg)
      (fun x hx => by have := hDψle x hx; have : 0 < pden a b r x := pden_pos; nlinarith)
    intro x hx y hy hxy
    have := this hx hy hxy
    simp only at this
    linarith
  have tψ := tendsto_of_antitoneOn_SR (r₀ := r₀) hr.2 hψanti (m := 0)
    (fun y hy => (hψpos y hy).le)
  set ℓψ := sInf (ψ '' S) with hℓψ
  have tI : Tendsto I (FF r₀ r₁ r₁) (𝓝 0) := tail_tendsto_zero hkint hr.2
  -- boundedness of φ when u < ∞
  have hbdd : (diffusionBoundaryTests a b r r₁).1 < ∞ →
      ∀ y ∈ TR r₁ r, φ y ≤ Real.exp ((diffusionBoundaryTests a b r r₁).1.toReal) := by
    intro hu y hy
    set U := (diffusionBoundaryTests a b r r₁).1.toReal
    set Mr : ℝ → ℝ := fun z => ∫ w in r..z, mden a b r w with hMr
    have hMrd : ∀ z ∈ JJ r₀ r₁, HasDerivAt Mr (mden a b r z) z :=
      fun z hz => hasDerivAt_primitive hm hrJ hz
    have hMrnn : ∀ z ∈ TR r₁ r, 0 ≤ Mr z := fun z hz =>
      intervalIntegral.integral_nonneg hz.1 (fun w hw =>
        (mden_pos hpos (mem_JJ_of_between hrJ (hT hz) hw.1 hw.2)).le)
    have hDle : ∀ z ∈ TR r₁ r, D z ≤ φ z * Mr z := by
      intro z hz
      have hsub : Icc r z ⊆ TR r₁ r := (TR_ordConnected r₁ r).out hrT hz
      have hmono : MonotoneOn (fun w => φ z * Mr w - D w) (Icc r z) := by
        apply monotoneOn_of_hasDeriv (ordConnected_Icc)
          (φ' := fun w => φ z * mden a b r w - mden a b r w * φ w)
        · intro w hw
          exact ((hMrd w (hT (hsub hw))).const_mul (φ z)).sub (hDd w (hT (hsub hw)))
        · intro w hw
          have h1 : φ w ≤ φ z := hφmono (hsub hw) hz hw.2
          have h2 := mden_pos (b := b) (r := r) hpos (hT (hsub hw))
          nlinarith
      have := hmono ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1
      simp only [hMr, intervalIntegral.integral_same, mul_zero, hD0] at this
      linarith
    have hPMc : ContinuousOn (fun z => pden a b r z * Mr z) (JJ r₀ r₁) :=
      hp.mul (continuousOn_primitive hm hrJ)
    have hlog : AntitoneOn (fun z => Real.log (φ z) - ∫ w in r..z, pden a b r w * Mr w)
        (TR r₁ r) := by
      have := monotoneOn_of_hasDeriv (TR_ordConnected r₁ r)
        (φ := fun z => -(Real.log (φ z) - ∫ w in r..z, pden a b r w * Mr w))
        (φ' := fun z => -(pden a b r z * D z / φ z - pden a b r z * Mr z))
        (fun z hz => ((hφd z (hT hz)).log (hφpos z hz).ne').sub
          (hasDerivAt_primitive hPMc hrJ (hT hz)) |>.neg)
        (fun z hz => by
          have h1 := hDle z hz
          have h2 := hφpos z hz
          have h3 : 0 < pden a b r z := pden_pos
          have : D z / φ z ≤ Mr z := by rw [div_le_iff₀ h2]; linarith
          have : pden a b r z * D z / φ z = pden a b r z * (D z / φ z) := by ring
          nlinarith)
      intro x hx y hy hxy
      have := this hx hy hxy
      simp only at this
      linarith
    have h1' := hlog hrT hy hy.1
    simp only [h1, Real.log_one, intervalIntegral.integral_same, sub_zero] at h1'
    have h2' : ∫ w in r..y, pden a b r w * Mr w ≤ U := by
      rcases hy.1.lt_or_eq with hlt | heq
      · have hyJ := hT hy
        have hcont : ContinuousOn (fun z => |∫ w in r..z, mden a b r w| * pden a b r z)
            (JJ r₀ r₁) := (continuousOn_primitive hm hrJ).abs.mul hp
        have := partial_le_lintegral hcont hrJ hyJ hy.1 (S := SR r₁ r)
          (fun z hz => ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩)
          (fun z hz => mul_nonneg (abs_nonneg _) pden_pos.le)
        rw [← tests_fst_right hrJ] at this
        have h3 := (ENNReal.ofReal_le_iff_le_toReal hu.ne).1 this
        have heq2 : ∫ w in r..y, pden a b r w * Mr w =
            ∫ z in r..y, |∫ w in r..z, mden a b r w| * pden a b r z := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [uIcc_of_le hy.1] at hz
          have hzT : z ∈ TR r₁ r := ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩
          simp only [hMr]
          rw [abs_of_nonneg (hMrnn z hzT)]; ring
        rw [heq2]; exact h3
      · rw [← heq, intervalIntegral.integral_same]; exact ENNReal.toReal_nonneg
    have hlogU : Real.log (φ y) ≤ U := by linarith
    have := Real.exp_le_exp.2 hlogU
    rwa [Real.exp_log (hφpos y hy)] at this
  -- in the case u < ∞, ψ → 0
  have hψ0 : (diffusionBoundaryTests a b r r₁).1 < ∞ → ℓψ = 0 := by
    intro hu
    have hb := hbdd hu
    set U := (diffusionBoundaryTests a b r r₁).1.toReal
    have t0 : Tendsto ψ (FF r₀ r₁ r₁) (𝓝 0) := by
      have tU : Tendsto (fun x => Real.exp U * I x) (FF r₀ r₁ r₁) (𝓝 0) := by
        simpa using tI.const_mul (Real.exp U)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tU
      · filter_upwards [eventually_SR (r₀ := r₀) hr.2] with x hx using (hψpos x hx).le
      · filter_upwards [eventually_SR (r₀ := r₀) hr.2] with x hx
        exact mul_le_mul_of_nonneg_right (hb x (SR_subset_TR hx)) (hInn x hx)
    exact tendsto_nhds_unique tψ t0
  -- extension of combinations to the whole interval
  have hext : ∀ α β : ℝ, 0 ≤ α → 0 < β → ∃ ψ' : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ' (JJ r₀ r₁) ∧
      (∀ x ∈ JJ r₀ r₁, ψ' x = a x / 2 * deriv (deriv ψ') x + b x * deriv ψ' x) ∧
      (∃ x ∈ JJ r₀ r₁, ψ' x ≠ 0) ∧
      ∀ᶠ x in FF r₀ r₁ r₁, ψ' x = α * φ x + β * ψ x ∧
        Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ' x = α * D x + β * DψF x := by
    intro α β hα hβ
    set χ : ℝ → ℝ := fun x => α * φ x + β * ψ x with hχ
    have hχC : ContDiffOn ℝ 2 χ S :=
      ((hC.mono hSJ).const_smul α).add (hψC.const_smul β) |>.congr (fun x _ => by simp [hχ])
    have hχd : ∀ x ∈ S, deriv χ x = α * deriv φ x + β * deriv ψ x := by
      intro x hx
      have h1 := (hasDerivAt_f_of_contDiff hC (hSJ hx)).const_mul α
      have h2 := ((hψC.differentiableOn (by norm_num)).differentiableAt
        (hSo.mem_nhds hx)).hasDerivAt.const_mul β
      exact (h1.add h2).deriv
    have hχe : ∀ x ∈ S, χ x = a x / 2 * deriv (deriv χ) x + b x * deriv χ x := by
      intro x hx
      have hev : deriv χ =ᶠ[𝓝 x] fun x => α * deriv φ x + β * deriv ψ x := by
        filter_upwards [hSo.mem_nhds hx] with z hz using hχd z hz
      have hd2 : deriv (deriv χ) x = α * deriv (deriv φ) x + β * deriv (deriv ψ) x := by
        rw [hev.deriv_eq]
        have hφ' : ContDiffOn ℝ 1 (deriv φ) (JJ r₀ r₁) :=
          hC.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
        have hψ' : ContDiffOn ℝ 1 (deriv ψ) S := hψC.deriv_of_isOpen hSo (by norm_num)
        have h1 := ((hφ'.differentiableOn (by norm_num)).differentiableAt
          (JJ_mem_nhds (hSJ hx))).hasDerivAt.const_mul α
        have h2 := ((hψ'.differentiableOn (by norm_num)).differentiableAt
          (hSo.mem_nhds hx)).hasDerivAt.const_mul β
        exact (h1.add h2).deriv
      rw [hd2, hχd x hx]
      have e1 := he x (hSJ hx)
      have e2 := hψe x hx
      simp only [hχ]
      linear_combination α * e1 + β * e2
    obtain ⟨y₀, hy₀⟩ := exists_SR hr.2
    obtain ⟨ψ', hC', he'', hv, hd⟩ := hivp y₀ (hSJ hy₀).1 (hSJ hy₀).2 (χ y₀) (deriv χ y₀)
    have heq : ∀ x ∈ S, ψ' x = χ x :=
      huniq S hSo (SR_ordConnected r₁ r) hSJ y₀ hy₀ ψ' χ (hC'.mono hSJ) hχC
        (fun x hx => he'' x (hSJ hx).1 (hSJ hx).2) hχe hv hd
    refine ⟨ψ', hC', fun x hx => he'' x hx.1 hx.2, ⟨y₀, hSJ hy₀, ?_⟩, ?_⟩
    · rw [heq y₀ hy₀]
      have := hφpos y₀ (SR_subset_TR hy₀)
      have := hψpos y₀ hy₀
      simp only [hχ]; positivity
    · filter_upwards [eventually_SR (r₀ := r₀) hr.2] with x hx
      refine ⟨heq x hx, ?_⟩
      have hev : ψ' =ᶠ[𝓝 x] χ := by
        filter_upwards [hSo.mem_nhds hx] with z hz using heq z hz
      rw [hev.deriv_eq, hχd x hx, ← hψD x hx]
      simp only [hD]; ring
  by_cases hreg : (diffusionBoundaryTests a b r r₁).1 < ∞ ∧ (diffusionBoundaryTests a b r r₁).2 < ∞
  · obtain ⟨hu, hv⟩ := hreg
    obtain ⟨hq0, hq1⟩ := hq₁ hu hv
    have hb := hbdd hu
    obtain ⟨Mb, hMb⟩ := reg_bound_right hrJ ha' hb' hpos hv
    set U := (diffusionBoundaryTests a b r r₁).1.toReal
    have tφ := tendsto_of_monotoneOn_SR (r₀ := r₀) hr.2 (hφmono.mono SR_subset_TR)
      (fun y hy => hb y (SR_subset_TR hy))
    set φe := sSup (φ '' S)
    have hDbd : ∀ y ∈ S, D y ≤ Real.exp U * Mb := by
      intro y hy
      have hyT := SR_subset_TR hy
      -- D y = ∫ mden φ ≤ φ y * ∫ mden
      have hsub : Icc r y ⊆ TR r₁ r := (TR_ordConnected r₁ r).out hrT hyT
      have hmono : MonotoneOn (fun w => φ y * (∫ z in r..w, mden a b r z) - D w) (Icc r y) := by
        apply monotoneOn_of_hasDeriv (ordConnected_Icc)
          (φ' := fun w => φ y * mden a b r w - mden a b r w * φ w)
        · intro w hw
          exact ((hasDerivAt_primitive hm hrJ (hT (hsub hw))).const_mul (φ y)).sub
            (hDd w (hT (hsub hw)))
        · intro w hw
          have h1 : φ w ≤ φ y := hφmono (hsub hw) hyT hw.2
          have h2 := mden_pos (b := b) (r := r) hpos (hT (hsub hw))
          nlinarith
      have h1 := hmono ⟨le_rfl, hyT.1⟩ ⟨hyT.1, le_rfl⟩ hyT.1
      simp only [intervalIntegral.integral_same, mul_zero, hD0] at h1
      have h2 := hMb y hy
      have h3 := hb y hyT
      have h4 : 0 ≤ ∫ z in r..y, mden a b r z := intervalIntegral.integral_nonneg hyT.1
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hrJ (hT hyT) hw.1 hw.2)).le)
      have h5 := hφpos y hyT
      nlinarith
    have tD := tendsto_of_monotoneOn_SR (r₀ := r₀) hr.2 (hDmono.monotoneOn.mono SR_subset_TR) hDbd
    set De := sSup (D '' S)
    have hφe1 : 1 ≤ φe := ge_of_tendsto tφ (by
      filter_upwards [eventually_SR (r₀ := r₀) hr.2] with y hy using hφ1 y (SR_subset_TR hy))
    obtain ⟨y₁, hy₁⟩ := exists_SR hr.2
    have hDy₁ : 0 < D y₁ := by
      have := hDmono hrT (SR_subset_TR hy₁) hy₁.1; rwa [hD0] at this
    have hDe : D y₁ ≤ De := ge_of_tendsto tD (by
      filter_upwards [eventually_SR (r₀ := r₀) hy₁.2] with y hy using
        hDmono.monotoneOn (SR_subset_TR hy₁) (SR_subset_TR (SR_mono hy₁ hy)) hy.1.le)
    have hφe0 : φe ≠ 0 := by linarith
    have tDψ : Tendsto DψF (FF r₀ r₁ r₁) (𝓝 (De * 0 - φe⁻¹)) :=
      (tD.mul tI).sub (tφ.inv₀ hφe0)
    set α := (1 - q₁) / φe with hα
    set β := q₁ * φe + (1 - q₁) * De with hβ
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ0 : 0 < β := by
      rcases hq0.lt_or_eq with h | h
      · have : 0 < q₁ * φe := mul_pos h (by linarith)
        have : 0 ≤ (1 - q₁) * De := mul_nonneg (by linarith) (by linarith)
        linarith
      · rw [hβ, ← h]; simp; linarith
    obtain ⟨ψ', hC', he'', hnz, hev⟩ := hext α β hα0 hβ0
    have hℓψ0 := hψ0 hu
    refine ⟨ψ', hC', fun x h0 h1 => he'' x ⟨h0, h1⟩, ⟨hnz.choose, hnz.choose_spec.1.1,
      hnz.choose_spec.1.2, hnz.choose_spec.2⟩, α * φe + β * 0, ?_, fun _ hv' => ?_, fun _ _ => ?_⟩
    · have := (tφ.const_mul α).add ((tψ.const_mul β))
      rw [hℓψ0] at this
      exact this.congr' (hev.mono fun x hx => hx.1.symm)
    · exact absurd hv' (ne_of_lt hv)
    · refine ⟨α * De + β * (De * 0 - φe⁻¹), ?_, ?_⟩
      · exact ((tD.const_mul α).add (tDψ.const_mul β)).congr' (hev.mono fun x hx => hx.2.symm)
      · rw [hα, hβ]; field_simp; ring
  · obtain ⟨ψ', hC', he'', hnz, hev⟩ := hext 0 1 le_rfl one_pos
    refine ⟨ψ', hC', fun x h0 h1 => he'' x ⟨h0, h1⟩, ⟨hnz.choose, hnz.choose_spec.1.1,
      hnz.choose_spec.1.2, hnz.choose_spec.2⟩, ℓψ, ?_, fun hu _ => hψ0 hu,
      fun hu hv => absurd ⟨hu, hv⟩ hreg⟩
    exact tψ.congr' (hev.mono fun x hx => by rw [hx.1]; ring)
