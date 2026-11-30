-- Prove2me | solution 1 for PeskirShiryaev.UltimateMaximum.brownian_drawdown_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:47:01.767933+00:00
-- url     : https://prove2.me/submissions/df6dc6ce-21b6-4975-bcdc-011aa6eb958f

import Mathlib
import Definitions.hex_35.hex_20.Def_RogersSatchell_Unbiased_Process
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory NNReal
open Filter Topology

namespace RSMaxTermR1

open RogersSatchell.Unbiased in
lemma hasLaw_logPrice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (c σ : ℝ) (t : ℝ≥0) :
    HasLaw (logPrice σ c B t) (gaussianReal (c * t) (⟨σ ^ 2, sq_nonneg σ⟩ * t)) P := by
  have h := hB.hasLaw_eval t
  have h2 : HasLaw (fun x : ℝ => σ * x + c * t) (gaussianReal (c * t) (⟨σ ^ 2, sq_nonneg σ⟩ * t))
      (gaussianReal 0 t) := by
    refine ⟨by fun_prop, ?_⟩
    have : (fun x : ℝ => σ * x + c * t) = (fun x => x + c * t) ∘ (fun x => σ * x) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1; ring
  exact h2.comp h

open RogersSatchell.Unbiased in
lemma cont_path {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (ω : Ω) : Continuous fun u : ℝ≥0 => logPrice σ c B u ω :=
  (continuous_const.mul (hcont ω)).add (continuous_const.mul NNReal.continuous_coe)

open RogersSatchell.Unbiased in
lemma le_runMax {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (t : ℝ≥0) (ω : Ω) {u : ℝ≥0} (hu : u ∈ Set.Icc 0 t) :
    logPrice σ c B u ω ≤ runMax σ c B t ω :=
  le_csSup ((isCompact_Icc.image (cont_path hcont σ c ω)).bddAbove) ⟨u, hu, rfl⟩

open RogersSatchell.Unbiased in
lemma aemeasurable_runMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (t : ℝ≥0) : AEMeasurable (runMax σ c B t) P := by
  let u : ℝ → ℝ≥0 := fun r => (min r t).toNNReal
  have hu : Continuous u := continuous_real_toNNReal.comp (continuous_id.min continuous_const)
  have hmem : ∀ r, u r ∈ Set.Icc 0 t := fun r => ⟨zero_le, by
      show (min r t).toNNReal ≤ t
      rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _⟩
  have hfix : ∀ v ∈ Set.Icc (0:ℝ≥0) t, u v = v := fun v hv => by
    show (min (v:ℝ) t).toNNReal = v
    rw [min_eq_left (NNReal.coe_le_coe.2 hv.2), Real.toNNReal_coe]
  refine AEMeasurable.isLUB (f := fun (q : ℚ) ω => logPrice σ c B (u q) ω)
    (fun q => ?_) (ae_of_all _ (fun ω => ?_))
  · exact ((hB.aemeasurable (u q)).const_mul σ).add_const _
  · have hX := cont_path hcont σ c ω
    have hK : BddAbove ((fun v => logPrice σ c B v ω) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hX).bddAbove
    have hne : ((fun v => logPrice σ c B v ω) '' Set.Icc 0 t).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hL := isLUB_csSup hne hK
    refine ⟨?_, ?_⟩
    · rintro y ⟨q, rfl⟩
      exact hL.1 ⟨u q, hmem q, rfl⟩
    · intro b hb
      apply hL.2
      rintro y ⟨v, hv, rfl⟩
      have hg : Continuous fun r : ℝ => logPrice σ c B (u r) ω := hX.comp hu
      have := Rat.denseRange_cast.induction_on (p := fun r : ℝ => logPrice σ c B (u r) ω ≤ b)
        (v : ℝ) (isClosed_le hg continuous_const) (fun q => hb ⟨q, rfl⟩)
      rw [hfix v hv] at this
      exact this

open RogersSatchell.Unbiased in
lemma runMax_mono {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (ω : Ω) {u u' : ℝ≥0} (h : u ≤ u') :
    runMax σ c B u ω ≤ runMax σ c B u' ω :=
  csSup_le_csSup ((isCompact_Icc.image (cont_path hcont σ c ω)).bddAbove)
    ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (Set.image_mono (Set.Icc_subset_Icc_right h))

open RogersSatchell.Unbiased in
lemma runMax_mem {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (u : ℝ≥0) (ω : Ω) :
    ∃ v ∈ Set.Icc (0:ℝ≥0) u, logPrice σ c B v ω = runMax σ c B u ω :=
  (isCompact_Icc.image (cont_path hcont σ c ω)).sSup_mem ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩

open RogersSatchell.Unbiased in
lemma runMax_past {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) {u s : ℝ≥0} (hus : u ≤ s) :
    ∃ Ψ : (Set.Iic s → ℝ) → ℝ, Measurable Ψ ∧
      ∀ ω, runMax σ c B u ω = Ψ (fun v : Set.Iic s => B v ω) := by
  let cl : ℝ → ℝ≥0 := fun r => (min r u).toNNReal
  have hcl : Continuous cl := continuous_real_toNNReal.comp (continuous_id.min continuous_const)
  have hmem : ∀ r, cl r ∈ Set.Icc 0 u := fun r => ⟨zero_le, by
      show (min r u).toNNReal ≤ u
      rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _⟩
  have hfix : ∀ v ∈ Set.Icc (0:ℝ≥0) u, cl v = v := fun v hv => by
    show (min (v:ℝ) u).toNNReal = v
    rw [min_eq_left (NNReal.coe_le_coe.2 hv.2), Real.toNNReal_coe]
  let w : ℚ → Set.Iic s := fun q => ⟨cl q, (hmem q).2.trans hus⟩
  refine ⟨fun p => ⨆ q : ℚ, (σ * p (w q) + c * ((w q : ℝ≥0) : ℝ)), ?_, fun ω => ?_⟩
  · exact Measurable.iSup (fun q => (by fun_prop :
      Measurable fun p : Set.Iic s → ℝ => σ * p (w q) + c * ((w q : ℝ≥0) : ℝ)))
  · symm
    apply IsLUB.ciSup_eq
    have hX := cont_path hcont σ c ω
    have hK : BddAbove ((fun v => logPrice σ c B v ω) '' Set.Icc 0 u) :=
      (isCompact_Icc.image hX).bddAbove
    have hne : ((fun v => logPrice σ c B v ω) '' Set.Icc 0 u).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hL := isLUB_csSup hne hK
    rw [show runMax σ c B u ω = sSup ((fun v => logPrice σ c B v ω) '' Set.Icc 0 u) from rfl]
    refine ⟨?_, ?_⟩
    · rintro y ⟨q, rfl⟩
      exact hL.1 ⟨cl q, hmem q, rfl⟩
    · intro b hb
      apply hL.2
      rintro y ⟨v, hv, rfl⟩
      have hg : Continuous fun r : ℝ => logPrice σ c B (cl r) ω := hX.comp hcl
      have := Rat.denseRange_cast.induction_on (p := fun r : ℝ => logPrice σ c B (cl r) ω ≤ b)
        (v : ℝ) (isClosed_le hg continuous_const) (fun q => hb ⟨q, rfl⟩)
      rw [hfix v hv] at this
      exact this

open RogersSatchell.Unbiased in

lemma markov_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (c σ : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (A : Set (Set.Iic s → ℝ)) (hA : MeasurableSet A) (E : Set Ω)
    (hE : E = (fun ω (v : Set.Iic s) => B v ω) ⁻¹' A) (hEm : NullMeasurableSet E P)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ ω, Set.indicator E (fun ω => f (logPrice σ c B t ω - logPrice σ c B s ω)) ω ∂P =
      P E * ∫⁻ ω, f (logPrice σ c B (t - s) ω) ∂P := by
  subst hE
  set Z := fun ω (v : Set.Iic s) => B v ω with hZ
  set Y := fun ω (r : ℝ≥0) => B (s + r) ω - B s ω with hY
  have hind : IndepFun Y Z P := hB.indepFun_shift s
  let φ : (ℝ≥0 → ℝ) → ENNReal := fun p => f (σ * p (t - s) + c * ((t - s : ℝ≥0) : ℝ))
  have hφ : Measurable φ := hf.comp (by fun_prop :
    Measurable fun p : ℝ≥0 → ℝ => σ * p (t - s) + c * ((t - s : ℝ≥0) : ℝ))
  have hψ : Measurable (A.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hA
  have hind2 := hind.comp hφ hψ
  have hYm : AEMeasurable (fun ω => B (s + (t - s)) ω - B s ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hφYm : AEMeasurable (φ ∘ Y) P := hf.comp_aemeasurable ((hYm.const_mul σ).add_const _)
  have hcomp : (A.indicator fun _ => (1:ENNReal)) ∘ Z = (Z ⁻¹' A).indicator 1 := by
    funext ω
    by_cases h : Z ω ∈ A
    · rw [Function.comp_apply, Set.indicator_of_mem h,
        Set.indicator_of_mem (show ω ∈ Z ⁻¹' A from h)]; rfl
    · rw [Function.comp_apply, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show ω ∉ Z ⁻¹' A from h)]
  have hψZm : AEMeasurable ((A.indicator fun _ => (1:ENNReal)) ∘ Z) P := by
    rw [hcomp]; exact aemeasurable_const.indicator₀ hEm
  have key := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hφYm hψZm hind2
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  have e1 : ∀ ω, Set.indicator (Z ⁻¹' A)
      (fun ω => f (logPrice σ c B t ω - logPrice σ c B s ω)) ω
      = ((φ ∘ Y) * ((A.indicator fun _ => (1:ENNReal)) ∘ Z)) ω := by
    intro ω
    have e : logPrice σ c B t ω - logPrice σ c B s ω =
        σ * Y ω (t - s) + c * ((t - s : ℝ≥0) : ℝ) := by
      show σ * B t ω + c * (t:ℝ) - (σ * B s ω + c * (s:ℝ)) =
        σ * (B (s + (t - s)) ω - B s ω) + c * ((t - s : ℝ≥0) : ℝ)
      rw [hts, NNReal.coe_sub hst]; ring
    rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply]
    by_cases h : Z ω ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' A from h), Set.indicator_of_mem h, mul_one]
      exact congrArg f e
    · rw [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' A from h), Set.indicator_of_notMem h,
        mul_zero]
  rw [lintegral_congr e1, key, mul_comm]
  congr 1
  · rw [hcomp, lintegral_indicator_one₀ hEm]
  · have h1 := hasLaw_logPrice (hB.shift s) c σ (t - s)
    have h2 := hasLaw_logPrice hB c σ (t - s)
    rw [show (∫⁻ ω, (φ ∘ Y) ω ∂P) =
        ∫⁻ ω, f (logPrice σ c (fun r ω => B (s + r) ω - B s ω) (t - s) ω) ∂P from rfl,
      ← lintegral_map' (f := f) hf.aemeasurable h1.aemeasurable,
      ← lintegral_map' (f := f) hf.aemeasurable h2.aemeasurable, h1.map_eq, h2.map_eq]

noncomputable def grid (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := k * t / 2 ^ n

lemma grid_coe (t : ℝ≥0) (n k : ℕ) : ((grid t n k : ℝ≥0) : ℝ) = k * t / 2 ^ n := by
  simp [grid]

lemma grid_mono (t : ℝ≥0) (n : ℕ) {j k : ℕ} (h : j ≤ k) : grid t n j ≤ grid t n k := by
  rw [← NNReal.coe_le_coe, grid_coe, grid_coe, div_le_div_iff_of_pos_right (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) t.2

lemma grid_top (t : ℝ≥0) (n : ℕ) : grid t n (2 ^ n) = t := by
  rw [← NNReal.coe_inj, grid_coe]; push_cast; field_simp

lemma grid_le (t : ℝ≥0) (n : ℕ) {k : ℕ} (h : k ≤ 2 ^ n) : grid t n k ≤ t :=
  (grid_mono t n h).trans_eq (grid_top t n)

lemma grid_zero (t : ℝ≥0) (n : ℕ) : grid t n 0 = 0 := by simp [grid]

lemma grid_sub (t : ℝ≥0) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((grid t n k : ℝ≥0) : ℝ) - grid t n (k - 1) = t / 2 ^ n := by
  rw [grid_coe, grid_coe, Nat.cast_sub hk]; push_cast; ring

open RogersSatchell.Unbiased in

def Ev {Ω : Type*} (σ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (a : ℝ) (n k : ℕ) : Set Ω :=
  {ω | a ≤ runMax σ c B (grid t n k) ω ∧ runMax σ c B (grid t n (k - 1)) ω < a}

open RogersSatchell.Unbiased in
noncomputable def Phi {Ω : Type*} (σ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (a : ℝ)
    (f : ℝ → ENNReal) (n : ℕ) (ω : Ω) : ENNReal :=
  ∑ k ∈ Finset.range (2 ^ n + 1), (Ev σ c B t a n k).indicator
    (fun ω => f (logPrice σ c B t ω - logPrice σ c B (grid t n k) ω)) ω

lemma Ev_disj {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    {σ c : ℝ} {t : ℝ≥0} {a : ℝ} {n j k : ℕ} (hjk : j < k) {ω : Ω}
    (hj : ω ∈ Ev σ c B t a n j) (hk : ω ∈ Ev σ c B t a n k) : False := by
  simp only [Ev, Set.mem_ofPred_eq] at hj hk
  have h1 := runMax_mono hcont σ c ω (grid_mono t n (show j ≤ k - 1 by omega))
  exact absurd (hj.1.trans h1) (not_le.2 hk.2)

open RogersSatchell.Unbiased in
lemma Phi_eq_of_mem {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    {σ c : ℝ} {t : ℝ≥0} {a : ℝ} (f : ℝ → ENNReal) {n k : ℕ}
    (hk : k ∈ Finset.range (2 ^ n + 1)) {ω : Ω} (hω : ω ∈ Ev σ c B t a n k) :
    Phi σ c B t a f n ω = f (logPrice σ c B t ω - logPrice σ c B (grid t n k) ω) := by
  unfold Phi
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hω _
  · intro j _ hjk
    apply Set.indicator_of_notMem
    intro hj
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Ev_disj hcont h hj hω
    · exact Ev_disj hcont h hω hj
  · intro h; exact absurd hk h

lemma Phi_eq_zero {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {σ c : ℝ} {t : ℝ≥0} {a : ℝ}
    (f : ℝ → ENNReal) {n : ℕ} {ω : Ω}
    (h : ∀ k ∈ Finset.range (2 ^ n + 1), ω ∉ Ev σ c B t a n k) :
    Phi σ c B t a f n ω = 0 :=
  Finset.sum_eq_zero (fun k hk => Set.indicator_of_notMem (h k hk) _)

lemma Phi_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    {σ c : ℝ} {t : ℝ≥0} {a : ℝ} (f : ℝ → ENNReal) {C : ENNReal} (hC : ∀ y, f y ≤ C)
    (n : ℕ) (ω : Ω) : Phi σ c B t a f n ω ≤ C := by
  by_cases h : ∃ k ∈ Finset.range (2 ^ n + 1), ω ∈ Ev σ c B t a n k
  · obtain ⟨k, hk, hω⟩ := h
    rw [Phi_eq_of_mem hcont f hk hω]; exact hC _
  · push_neg at h
    rw [Phi_eq_zero f h]; exact bot_le

lemma Ev_past {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (t : ℝ≥0) (a : ℝ) (n k : ℕ) :
    ∃ A : Set (Set.Iic (grid t n k) → ℝ), MeasurableSet A ∧
      Ev σ c B t a n k = (fun ω (v : Set.Iic (grid t n k)) => B v ω) ⁻¹' A := by
  obtain ⟨Ψ1, hΨ1, e1⟩ := runMax_past hcont σ c (le_refl (grid t n k))
  obtain ⟨Ψ2, hΨ2, e2⟩ := runMax_past hcont σ c (grid_mono t n (Nat.sub_le k 1))
  refine ⟨{p | a ≤ Ψ1 p ∧ Ψ2 p < a},
    (measurableSet_le measurable_const hΨ1).inter (measurableSet_lt hΨ2 measurable_const), ?_⟩
  ext ω
  simp only [Ev, Set.mem_ofPred_eq, Set.mem_preimage, e1, e2]

lemma Ev_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (t : ℝ≥0) (a : ℝ) (n k : ℕ) : NullMeasurableSet (Ev σ c B t a n k) P :=
  (nullMeasurableSet_le aemeasurable_const (aemeasurable_runMax hB hcont σ c _)).inter
    (nullMeasurableSet_lt (aemeasurable_runMax hB hcont σ c _) aemeasurable_const)

open RogersSatchell.Unbiased in
lemma term_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (t : ℝ≥0) (a : ℝ) (g : ℝ → ENNReal) (hg : Measurable g) {n k : ℕ}
    (hk : k ∈ Finset.range (2 ^ n + 1)) :
    ∫⁻ ω, (Ev σ c B t a n k).indicator
        (fun ω => g (logPrice σ c B t ω - logPrice σ c B (grid t n k) ω)) ω ∂P
      = P (Ev σ c B t a n k) * ∫⁻ ω, g (logPrice σ c B (t - grid t n k) ω) ∂P := by
  obtain ⟨A, hA, hE⟩ := Ev_past hcont σ c t a n k
  exact markov_term hB c σ (grid_le t n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) A hA _ hE
    (Ev_null hB hcont σ c t a n k) g hg

open RogersSatchell.Unbiased in
lemma term_aemeas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (t : ℝ≥0) (a : ℝ) (g : ℝ → ENNReal) (hg : Measurable g) (n k : ℕ) :
    AEMeasurable ((Ev σ c B t a n k).indicator
        (fun ω => g (logPrice σ c B t ω - logPrice σ c B (grid t n k) ω))) P := by
  exact (hg.comp_aemeasurable ((hasLaw_logPrice hB c σ t).aemeasurable.sub
    (hasLaw_logPrice hB c σ _).aemeasurable)).indicator₀ (Ev_null hB hcont σ c t a n k)

lemma Phi_aemeas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (t : ℝ≥0) (a : ℝ) (g : ℝ → ENNReal) (hg : Measurable g) (n : ℕ) :
    AEMeasurable (Phi σ c B t a g n) P := by
  unfold Phi
  exact Finset.aemeasurable_fun_sum _ (fun k _ => term_aemeas hB hcont c σ t a g hg n k)

lemma disc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (t : ℝ≥0) (a : ℝ) (f f' : ℝ → ENNReal) (hf : Measurable f) (hf' : Measurable f')
    (hF : ∀ r : ℝ≥0, ∫⁻ ω, f (RogersSatchell.Unbiased.logPrice σ c B r ω) ∂P =
      ∫⁻ ω, f' (RogersSatchell.Unbiased.logPrice σ c B r ω) ∂P) (n : ℕ) :
    ∫⁻ ω, Phi σ c B t a f n ω ∂P = ∫⁻ ω, Phi σ c B t a f' n ω ∂P := by
  unfold Phi
  rw [lintegral_finsetSum' _ (fun k _ => term_aemeas hB hcont c σ t a f hf n k),
    lintegral_finsetSum' _ (fun k _ => term_aemeas hB hcont c σ t a f' hf' n k)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [term_eq hB hcont c σ t a f hf hk, term_eq hB hcont c σ t a f' hf' hk, hF]

open RogersSatchell.Unbiased in
lemma Phi_tendsto {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => B t ω)
    (σ c : ℝ) (t : ℝ≥0) (a : ℝ) (ha : 0 < a) (f : ℝ → ENNReal) (ω : Ω)
    (h0 : B 0 ω = 0) (hG : a ≤ runMax σ c B t ω)
    (hfc : ContinuousAt f (logPrice σ c B t ω - a)) :
    Tendsto (fun n => Phi σ c B t a f n ω) atTop (𝓝 (f (logPrice σ c B t ω - a))) := by
  classical
  have hex : ∀ n : ℕ, ∃ k, a ≤ runMax σ c B (grid t n k) ω :=
    fun n => ⟨2 ^ n, by rw [grid_top]; exact hG⟩
  let K : ℕ → ℕ := fun n => Nat.find (hex n)
  have hKspec : ∀ n, a ≤ runMax σ c B (grid t n (K n)) ω := fun n => Nat.find_spec (hex n)
  have hKle : ∀ n, K n ≤ 2 ^ n := fun n => Nat.find_min' (hex n) (by rw [grid_top]; exact hG)
  have hK0 : ∀ n, K n ≠ 0 := by
    intro n h
    have := hKspec n
    rw [h, grid_zero] at this
    have e : runMax σ c B 0 ω = 0 := by
      show sSup _ = _
      rw [Set.Icc_self, Set.image_singleton, csSup_singleton]
      simp [logPrice, h0]
    linarith
  have hKmin : ∀ n, runMax σ c B (grid t n (K n - 1)) ω < a := fun n =>
    not_le.1 (Nat.find_min (hex n) (show K n - 1 < K n by have := hK0 n; omega))
  have hPhi : ∀ n, Phi σ c B t a f n ω =
      f (logPrice σ c B t ω - logPrice σ c B (grid t n (K n)) ω) := fun n =>
    Phi_eq_of_mem hcont f (Finset.mem_range.2 (Nat.lt_succ_of_le (hKle n))) ⟨hKspec n, hKmin n⟩
  refine Tendsto.congr (fun n => (hPhi n).symm) ?_
  refine hfc.tendsto.comp (tendsto_const_nhds.sub ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hUC := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    (cont_path hcont σ c ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδε⟩ := hUC ε hε
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((t:ℝ) / δ) (one_lt_two : (1:ℝ) < 2)
  refine ⟨N, fun n hn => ?_⟩
  have hstep : (t:ℝ) / 2 ^ n < δ := by
    have h2 : (2:ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hk1 : 1 ≤ K n := Nat.one_le_iff_ne_zero.2 (hK0 n)
  have hgk : grid t n (K n) ≤ t := grid_le t n (hKle n)
  have hg1k : grid t n (K n - 1) ≤ grid t n (K n) := grid_mono t n (Nat.sub_le _ 1)
  obtain ⟨v, hv, hXv⟩ := runMax_mem hcont σ c (grid t n (K n)) ω
  have hva : a ≤ logPrice σ c B v ω := hXv ▸ hKspec n
  have hv1 : grid t n (K n - 1) < v := by
    by_contra hcon
    push_neg at hcon
    have := le_runMax hcont σ c (grid t n (K n - 1)) ω (u := v) ⟨zero_le, hcon⟩
    linarith [hKmin n]
  have hX1 : logPrice σ c B (grid t n (K n - 1)) ω < a :=
    lt_of_le_of_lt (le_runMax hcont σ c _ ω ⟨zero_le, le_rfl⟩) (hKmin n)
  have hdiff := grid_sub t n hk1
  have hmemt : ∀ u, u ≤ grid t n (K n) → u ∈ Set.Icc (0:ℝ≥0) t :=
    fun u hu => ⟨zero_le, hu.trans hgk⟩
  have hvle : (v : ℝ) ≤ grid t n (K n) := NNReal.coe_le_coe.2 hv.2
  have hv1' : ((grid t n (K n - 1) : ℝ≥0) : ℝ) < v := NNReal.coe_lt_coe.2 hv1
  have d1 : dist (grid t n (K n)) v < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have d2 : dist (grid t n (K n)) (grid t n (K n - 1)) < δ := by
    rw [NNReal.dist_eq, hdiff, abs_of_nonneg (by positivity)]; exact hstep
  have e1 := hδε _ (hmemt _ le_rfl) _ (hmemt _ hv.2) d1
  have e2 := hδε _ (hmemt _ le_rfl) _ (hmemt _ hg1k) d2
  rw [Real.dist_eq] at e1 e2 ⊢
  rw [abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

open RogersSatchell.Unbiased in
lemma ae_logPrice_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (c σ : ℝ) (hσ : 0 < σ) (t : ℝ≥0) (ht : t ≠ 0)
    (a : ℝ) : ∀ᵐ ω ∂P, logPrice σ c B t ω ≠ a := by
  have hl := hasLaw_logPrice hB c σ t
  have hv0 : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    exact NNReal.coe_ne_zero.1 (pow_ne_zero 2 hσ.ne')
  have h1 : gaussianReal (c * t) (⟨σ ^ 2, sq_nonneg σ⟩ * t) {a} = 0 :=
    gaussianReal_absolutelyContinuous _ (mul_ne_zero hv0 ht) (Real.volume_singleton)
  rw [← hl.map_eq, Measure.map_apply₀ hl.aemeasurable
    (measurableSet_singleton a).nullMeasurableSet] at h1
  rw [ae_iff]
  convert h1 using 2
  ext ω; simp

open RogersSatchell.Unbiased in

theorem R1pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hcont : ∀ ω, Continuous fun t => B t ω)
    (c σ : ℝ) (hσ : 0 < σ) (t : ℝ≥0) (ht : t ≠ 0) (a : ℝ) (ha : 0 < a)
    (f f' : ℝ → ENNReal) (hf : Measurable f) (hf' : Measurable f')
    (C : ENNReal) (hC : C ≠ ⊤) (hfC : ∀ y, f y ≤ C) (hf'C : ∀ y, f' y ≤ C)
    (hfc : ∀ y, y ≠ 0 → ContinuousAt f y) (hf'c : ∀ y, y ≠ 0 → ContinuousAt f' y)
    (hF : ∀ r : ℝ≥0, ∫⁻ ω, f (logPrice σ c B r ω) ∂P = ∫⁻ ω, f' (logPrice σ c B r ω) ∂P) :
    ∫⁻ ω, Set.indicator {ω | a ≤ runMax σ c B t ω} (fun ω => f (logPrice σ c B t ω - a)) ω ∂P =
    ∫⁻ ω, Set.indicator {ω | a ≤ runMax σ c B t ω}
      (fun ω => f' (logPrice σ c B t ω - a)) ω ∂P := by
  have hne := ae_logPrice_ne hB c σ hσ t ht a
  have lim : ∀ g : ℝ → ENNReal, Measurable g → (∀ y, g y ≤ C) →
      (∀ y, y ≠ 0 → ContinuousAt g y) →
      Tendsto (fun n => ∫⁻ ω, Phi σ c B t a g n ω ∂P) atTop
        (𝓝 (∫⁻ ω, Set.indicator {ω | a ≤ runMax σ c B t ω}
          (fun ω => g (logPrice σ c B t ω - a)) ω ∂P)) := by
    intro g hg hgC hgc
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => C)
      (fun n => Phi_aemeas hB hcont c σ t a g hg n)
      (fun n => ae_of_all _ (fun ω => Phi_le hcont g hgC n ω)) (by simpa using hC) ?_
    filter_upwards [hB.eval_zero_ae_eq_zero, hne] with ω h0 hX
    by_cases hG : a ≤ runMax σ c B t ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | a ≤ runMax σ c B t ω} from hG)]
      exact Phi_tendsto hcont σ c t a ha g ω h0 hG (hgc _ (sub_ne_zero.2 hX))
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ runMax σ c B t ω} from hG)]
      refine tendsto_const_nhds.congr (fun n => (Phi_eq_zero g (fun k hk hω => hG ?_)).symm)
      exact hω.1.trans (runMax_mono hcont σ c ω
        (grid_le t n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
  exact tendsto_nhds_unique ((lim f hf hfC hfc).congr
    (fun n => disc hB hcont c σ t a f f' hf hf' hF n)) (lim f' hf' hf'C hf'c)

end RSMaxTermR1


set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory NNReal
open Filter Topology
open scoped ENNReal

namespace PSRefl
open RogersSatchell.Unbiased PeskirShiryaev.UltimateMaximum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

lemma logPrice_eq (W : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) : logPrice 1 0 W r ω = W r ω := by
  simp [logPrice]

lemma runMax_eq (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runMax 1 0 W t ω = maximum W t ω := by
  unfold runMax maximum
  congr 1
  ext x
  simp [logPrice]

lemma maximum_zero' (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : maximum W 0 ω = W 0 ω := by
  unfold maximum
  have : {x | ∃ s : ℝ≥0, s ≤ 0 ∧ W s ω = x} = {W 0 ω} := by
    ext x; simp [eq_comm]
  rw [this, csSup_singleton]

lemma le_maximum' (hcont : ∀ ω, Continuous fun t => W t ω) (t : ℝ≥0) (ω : Ω) :
    W t ω ≤ maximum W t ω := by
  rw [← runMax_eq, ← logPrice_eq W t ω]
  exact RSMaxTermR1.le_runMax hcont 1 0 t ω ⟨zero_le, le_rfl⟩

lemma measurable_maximum' (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0) : Measurable (maximum W u) := by
  obtain ⟨Ψ, hΨ, e⟩ := RSMaxTermR1.runMax_past hcont 1 0 (le_refl u)
  have : maximum W u = fun ω => Ψ (fun v : Set.Iic u => W v ω) :=
    funext fun ω => by rw [← runMax_eq, e]
  rw [this]
  exact hΨ.comp (measurable_pi_lambda _ fun v => hmeas v)

lemma sym_lintegral (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t)) (r : ℝ≥0)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (W r ω) ∂P = ∫⁻ ω, g (-(W r ω)) ∂P := by
  have h := hB.hasLaw_eval r
  have e1 : ∫⁻ ω, g (W r ω) ∂P = ∫⁻ x, g x ∂(gaussianReal 0 r) := by
    rw [← h.map_eq, lintegral_map hg (hmeas r)]
  have e2 : ∫⁻ ω, g (-(W r ω)) ∂P = ∫⁻ x, g (-x) ∂(gaussianReal 0 r) := by
    rw [← h.map_eq, lintegral_map (f := fun x => g (-x)) (hg.comp measurable_neg) (hmeas r)]
  have e3 : ∫⁻ x, g (-x) ∂(gaussianReal 0 r) = ∫⁻ x, g x ∂(gaussianReal 0 r) := by
    rw [← lintegral_map hg measurable_neg, gaussianReal_map_neg, neg_zero]
  rw [e1, e2, e3]

lemma ae_ne (hB : IsBrownianReal W P) (t : ℝ≥0) (ht : t ≠ 0) (a : ℝ) :
    ∀ᵐ ω ∂P, W t ω ≠ a := by
  have := RSMaxTermR1.ae_logPrice_ne hB 0 1 one_pos t ht a
  simpa only [logPrice_eq] using this

theorem R1 (hB : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (t : ℝ≥0) (ht : t ≠ 0) (a : ℝ) (ha : 0 < a)
    (f f' : ℝ → ℝ≥0∞) (hf : Measurable f) (hf' : Measurable f')
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hfC : ∀ y, f y ≤ C) (hf'C : ∀ y, f' y ≤ C)
    (hfc : ∀ y, y ≠ 0 → ContinuousAt f y) (hf'c : ∀ y, y ≠ 0 → ContinuousAt f' y)
    (hF : ∀ r : ℝ≥0, ∫⁻ ω, f (W r ω) ∂P = ∫⁻ ω, f' (W r ω) ∂P) :
    ∫⁻ ω, Set.indicator {ω | a ≤ maximum W t ω} (fun ω => f (W t ω - a)) ω ∂P =
    ∫⁻ ω, Set.indicator {ω | a ≤ maximum W t ω} (fun ω => f' (W t ω - a)) ω ∂P := by
  have := RSMaxTermR1.R1pair hB hcont 0 1 one_pos t ht a ha f f' hf hf' C hC hfC hf'C hfc hf'c
    (by simpa only [logPrice_eq] using hF)
  simpa only [logPrice_eq, runMax_eq] using this

lemma ind_contAt (s : Set ℝ) (hs : IsOpen s) (hs' : IsOpen (sᶜ \ {0})) (y : ℝ) (hy : y ≠ 0)
    (hcover : y ∈ s ∨ y ∈ sᶜ \ {0}) :
    ContinuousAt (s.indicator (fun _ => (1 : ℝ≥0∞))) y := by
  rcases hcover with h | h
  · refine (continuousAt_const (y := (1 : ℝ≥0∞))).congr ?_
    filter_upwards [hs.mem_nhds h] with z hz
    simp [Set.indicator_of_mem hz]
  · refine (continuousAt_const (y := (0 : ℝ≥0∞))).congr ?_
    filter_upwards [hs'.mem_nhds h] with z hz
    simp [Set.indicator_of_notMem hz.1]

theorem tail (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (t : ℝ≥0) (ht : t ≠ 0) (a : ℝ) (ha : 0 < a) :
    P {ω | a ≤ maximum W t ω} = 2 * P {ω | a < W t ω} := by
  set f : ℝ → ℝ≥0∞ := (Set.Ioi (0:ℝ)).indicator (fun _ => 1) with hfdef
  set f' : ℝ → ℝ≥0∞ := (Set.Iio (0:ℝ)).indicator (fun _ => 1) with hf'def
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hf' : Measurable f' := measurable_const.indicator measurableSet_Iio
  have hfc : ∀ y, y ≠ 0 → ContinuousAt f y := by
    intro y hy
    apply ind_contAt _ isOpen_Ioi _ y hy
    · rcases lt_or_gt_of_ne hy with h | h
      · right; exact ⟨fun h' => absurd (h'.trans h) (lt_irrefl _), hy⟩
      · left; exact h
    · have : (Set.Ioi (0:ℝ))ᶜ \ {0} = Set.Iio 0 := by
        ext z; simp only [Set.mem_diff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_singleton_iff,
          Set.mem_Iio, not_lt]; constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 h2
        · intro h; exact ⟨h.le, h.ne⟩
      rw [this]; exact isOpen_Iio
  have hf'c : ∀ y, y ≠ 0 → ContinuousAt f' y := by
    intro y hy
    apply ind_contAt _ isOpen_Iio _ y hy
    · rcases lt_or_gt_of_ne hy with h | h
      · left; exact h
      · right; exact ⟨fun h' => absurd (h'.trans h) (lt_irrefl _), hy⟩
    · have : (Set.Iio (0:ℝ))ᶜ \ {0} = Set.Ioi 0 := by
        ext z; simp only [Set.mem_diff, Set.mem_compl_iff, Set.mem_Iio, Set.mem_singleton_iff,
          Set.mem_Ioi, not_lt]; constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
        · intro h; exact ⟨h.le, h.ne'⟩
      rw [this]; exact isOpen_Ioi
  have hF : ∀ r : ℝ≥0, ∫⁻ ω, f (W r ω) ∂P = ∫⁻ ω, f' (W r ω) ∂P := by
    intro r
    rw [sym_lintegral hB hmeas r f hf]
    congr 1; funext ω
    by_cases h : W r ω < 0
    · simp [hfdef, hf'def, Set.indicator, h]
    · simp [hfdef, hf'def, Set.indicator, h, not_lt.1 h]
  have key := R1 hB hcont t ht a ha f f' hf hf' 1 ENNReal.one_ne_top
    (fun y => by simp only [hfdef, Set.indicator]; split_ifs <;> simp)
    (fun y => by simp only [hf'def, Set.indicator]; split_ifs <;> simp) hfc hf'c hF
  have hSm := measurable_maximum' hmeas hcont t
  set A := {ω | a ≤ maximum W t ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hSm
  have e1 : ∀ ω, A.indicator (fun ω => f (W t ω - a)) ω =
      (A ∩ {ω | a < W t ω}).indicator 1 ω := by
    intro ω
    simp only [hfdef, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi,
      sub_pos, Pi.one_apply, hA]
    split_ifs <;> tauto
  have e2 : ∀ ω, A.indicator (fun ω => f' (W t ω - a)) ω =
      (A ∩ {ω | W t ω < a}).indicator 1 ω := by
    intro ω
    simp only [hf'def, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio,
      sub_neg, Pi.one_apply, hA]
    split_ifs <;> tauto
  have hm1 : MeasurableSet {ω | a < W t ω} := measurableSet_lt measurable_const (hmeas t)
  have hm2 : MeasurableSet {ω | W t ω < a} := measurableSet_lt (hmeas t) measurable_const
  rw [lintegral_congr e1, lintegral_congr e2, lintegral_indicator_one (hAm.inter hm1),
    lintegral_indicator_one (hAm.inter hm2)] at key
  have hsub : {ω | a < W t ω} ⊆ A := fun ω h => h.le.trans (le_maximum' hcont t ω)
  rw [Set.inter_eq_right.2 hsub] at key
  have hnull : P {ω | W t ω ≠ a}ᶜ = 0 := by
    have := ae_ne hB t ht a
    rw [ae_iff] at this
    have hc : {ω | W t ω ≠ a}ᶜ = {ω | ¬ W t ω ≠ a} := by ext; simp
    rw [hc]; exact this
  rw [← measure_inter_conull hnull]
  have hsplit : A ∩ {ω | W t ω ≠ a} = {ω | a < W t ω} ∪ (A ∩ {ω | W t ω < a}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h2 with h | h
      · right; exact ⟨h1, h⟩
      · left; exact h
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨hsub h, h.ne'⟩
      · exact ⟨h1, h2.ne⟩
  rw [hsplit, measure_union _ (hAm.inter hm2), ← key, two_mul]
  rw [Set.disjoint_left]
  rintro ω h1 ⟨_, h2⟩
  exact lt_asymm (show a < W t ω from h1) (show W t ω < a from h2)

theorem tail_abs (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (t : ℝ≥0) (ht : t ≠ 0) (a : ℝ) (ha : 0 < a) :
    P {ω | a ≤ |W t ω|} = 2 * P {ω | a < W t ω} := by
  have hm1 : MeasurableSet {ω | a < W t ω} := measurableSet_lt measurable_const (hmeas t)
  have hm2 : MeasurableSet {ω | W t ω < -a} := measurableSet_lt (hmeas t) measurable_const
  have hsym : P {ω | W t ω < -a} = P {ω | a < W t ω} := by
    have := sym_lintegral hB hmeas t ((Set.Ioi a).indicator (fun _ => (1:ℝ≥0∞)))
      (measurable_const.indicator measurableSet_Ioi)
    have e1 : ∀ ω, (Set.Ioi a).indicator (fun _ => (1:ℝ≥0∞)) (W t ω) =
        {ω | a < W t ω}.indicator 1 ω := by
      intro ω; simp [Set.indicator]
    have e2 : ∀ ω, (Set.Ioi a).indicator (fun _ => (1:ℝ≥0∞)) (-W t ω) =
        {ω | W t ω < -a}.indicator 1 ω := by
      intro ω; simp only [Set.indicator, Set.mem_Ioi, Set.mem_setOf_eq, Pi.one_apply]
      congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    rw [lintegral_congr e1, lintegral_congr e2, lintegral_indicator_one hm1,
      lintegral_indicator_one hm2] at this
    exact this.symm
  have hn1 : P {ω | W t ω ≠ a}ᶜ = 0 := by
    have := ae_ne hB t ht a; rw [ae_iff] at this
    have hc : {ω | W t ω ≠ a}ᶜ = {ω | ¬ W t ω ≠ a} := by ext; simp
    rw [hc]; exact this
  have hn2 : P {ω | W t ω ≠ -a}ᶜ = 0 := by
    have := ae_ne hB t ht (-a); rw [ae_iff] at this
    have hc : {ω | W t ω ≠ -a}ᶜ = {ω | ¬ W t ω ≠ -a} := by ext; simp
    rw [hc]; exact this
  rw [← measure_inter_conull hn1, ← measure_inter_conull hn2]
  have hsplit : {ω | a ≤ |W t ω|} ∩ {ω | W t ω ≠ a} ∩ {ω | W t ω ≠ -a} =
      {ω | a < W t ω} ∪ {ω | W t ω < -a} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union, ne_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_abs'.1 h1 with h | h
      · right; exact lt_of_le_of_ne h h3
      · left; exact lt_of_le_of_ne h (Ne.symm h2)
    · rintro (h | h)
      · exact ⟨⟨h.le.trans (le_abs_self _), h.ne'⟩, by intro e; linarith⟩
      · exact ⟨⟨le_abs'.2 (Or.inl h.le), by intro e; linarith⟩, h.ne⟩
  rw [hsplit, measure_union _ hm2, hsym, two_mul]
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp only [Set.mem_setOf_eq] at h1 h2
  linarith

theorem identDistrib (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0) :
    IdentDistrib (maximum W u) (fun ω => |W u ω|) P P := by
  have hSm := measurable_maximum' hmeas hcont u
  have habs : Measurable fun ω => |W u ω| := continuous_abs.measurable.comp (hmeas u)
  refine ⟨hSm.aemeasurable, habs.aemeasurable, ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · apply Measure.map_congr
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
    rw [maximum_zero', h, abs_zero]
  refine Measure.ext_of_Ici _ _ (fun a => ?_)
  rw [Measure.map_apply hSm measurableSet_Ici, Measure.map_apply habs measurableSet_Ici]
  show P {ω | a ≤ maximum W u ω} = P {ω | a ≤ |W u ω|}
  by_cases ha : 0 < a
  · rw [tail hB hmeas hcont u hu a ha, tail_abs hB hmeas u hu a ha]
  · push Not at ha
    have h2 : {ω | a ≤ |W u ω|} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ha.trans (abs_nonneg _)
    rw [h2]
    have : ∀ᵐ ω ∂P, a ≤ maximum W u ω := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
      have := RSMaxTermR1.le_runMax hcont 1 0 u ω (u := 0) ⟨le_rfl, zero_le⟩
      rw [runMax_eq, logPrice_eq, h] at this
      linarith
    rw [measure_congr (show {ω | a ≤ maximum W u ω} =ᵐ[P] (Set.univ : Set Ω) by
      filter_upwards [this] with ω hω
      exact propext ⟨fun _ => trivial, fun _ => hω⟩)]

end PSRefl


set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory NNReal
open Filter Topology
open scoped ENNReal

namespace PSRefl
open RogersSatchell.Unbiased PeskirShiryaev.UltimateMaximum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}


theorem sym_zero (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (u : ℝ≥0) (hu : u ≠ 0) (a : ℝ) (ha : 0 < a) :
    ∫ ω, Set.indicator {ω | a ≤ maximum W u ω} (fun ω => W u ω - a) ω ∂P = 0 := by
  have hSm := measurable_maximum' hmeas hcont u
  set A := {ω | a ≤ maximum W u ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hSm
  let fM : ℕ → ℝ → ℝ≥0∞ := fun M y => ENNReal.ofReal (min y M)
  have hfMm : ∀ M, Measurable (fM M) := fun M =>
    ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const)
  have hfMc : ∀ M, Continuous (fM M) := fun M =>
    ENNReal.continuous_ofReal.comp (continuous_id.min continuous_const)
  have step : ∀ M : ℕ, ∫⁻ ω, A.indicator (fun ω => fM M (W u ω - a)) ω ∂P =
      ∫⁻ ω, A.indicator (fun ω => fM M (-(W u ω - a))) ω ∂P := by
    intro M
    exact R1 hB hcont u hu a ha (fM M) (fun y => fM M (-y)) (hfMm M)
      ((hfMm M).comp measurable_neg) (ENNReal.ofReal M) ENNReal.ofReal_ne_top
      (fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (fun y _ => (hfMc M).continuousAt) (fun y _ => ((hfMc M).comp continuous_neg).continuousAt)
      (fun r => sym_lintegral hB hmeas r (fM M) (hfMm M))
  have lim : ∀ g : Ω → ℝ, Measurable g →
      Tendsto (fun M : ℕ => ∫⁻ ω, A.indicator (fun ω => fM M (g ω)) ω ∂P) atTop
        (𝓝 (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (g ω)) ω ∂P)) := by
    intro g hg
    refine lintegral_tendsto_of_tendsto_of_monotone (fun M => ?_) (ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => ?_)
    · exact (((hfMm M).comp hg).indicator hAm).aemeasurable
    · intro M N hMN
      simp only [Set.indicator]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hMN))
      · exact le_rfl
    · by_cases h : ω ∈ A
      · simp only [Set.indicator_of_mem h]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈g ω⌉₊) (fun M hM => ?_)
        exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))
      · simp only [Set.indicator_of_notMem h]; exact tendsto_const_nhds
  have hX := hmeas u
  have eq1 := tendsto_nhds_unique ((lim _ (hX.sub_const a)).congr step)
    (lim _ ((hX.sub_const a).neg))
  have hint : Integrable (A.indicator (fun ω => W u ω - a)) P :=
    ((hB.integrable_eval u).sub (integrable_const a)).indicator hAm
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  have e1 : ∀ ω, ENNReal.ofReal (A.indicator (fun ω => W u ω - a) ω) =
      A.indicator (fun ω => ENNReal.ofReal (W u ω - a)) ω := by
    intro ω; by_cases h : ω ∈ A <;> simp [h]
  have e2 : ∀ ω, ENNReal.ofReal (-A.indicator (fun ω => W u ω - a) ω) =
      A.indicator (fun ω => ENNReal.ofReal (-(W u ω - a))) ω := by
    intro ω; by_cases h : ω ∈ A <;> simp [h]
  rw [lintegral_congr e1, lintegral_congr e2, eq1, sub_self]

lemma path_id (d S X : ℝ) :
    (max d S - X) ^ 2 = (d - X) ^ 2 + ∫ a in Set.Ioi d, (if a ≤ S then 2 * (a - X) else 0) := by
  rcases le_or_gt S d with h | h
  · rw [max_eq_left h]
    have : ∫ a in Set.Ioi d, (if a ≤ S then 2 * (a - X) else 0) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro a ha
      rw [if_neg (by simp only [Set.mem_Ioi] at ha; linarith)]
    rw [this, add_zero]
  · rw [max_eq_right h.le]
    have e : (fun a => if a ≤ S then 2 * (a - X) else 0) =
        (Set.Iic S).indicator (fun a => 2 * (a - X)) := by
      funext a; simp [Set.indicator]
    rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le h.le]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => (a - X) ^ 2)
      (f' := fun a => 2 * (a - X)) (a := d) (b := S)
      (fun a _ => by
        have h := ((hasDerivAt_id a).sub_const X).pow 2
        convert h using 1
        all_goals first | rfl | (funext x; simp) | simp)
      ((by fun_prop : Continuous fun a : ℝ => 2 * (a - X)).intervalIntegrable _ _)
    rw [this]; ring

theorem second_moment (hB : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (d : ℝ) (hd : 0 ≤ d) (u : ℝ≥0) :
    Integrable (fun ω => (max d (maximum W u ω) - W u ω) ^ 2) P ∧
    ∫ ω, (max d (maximum W u ω) - W u ω) ^ 2 ∂P = d ^ 2 + u := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hae : (fun ω => (max d (maximum W 0 ω) - W 0 ω) ^ 2) =ᵐ[P] fun _ => d ^ 2 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
      rw [maximum_zero', h, max_eq_left hd, sub_zero]
    refine ⟨(integrable_const _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]; simp
  set S := maximum W u with hSdef
  set X := W u with hXdef
  have hSm : Measurable S := measurable_maximum' hmeas hcont u
  have hXm : Measurable X := hmeas u

  have hX2 : Integrable (fun ω => X ω ^ 2) P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_sq
  have hXi : Integrable X P := hB.integrable_eval u
  have hS2 : Integrable (fun ω => S ω ^ 2) P := by
    have hid := (identDistrib hB hmeas hcont u).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
    have h2 : Integrable ((fun x : ℝ => x ^ 2) ∘ fun ω => |X ω|) P := by
      simpa [Function.comp_def, sq_abs] using hX2
    exact hid.symm.integrable_snd h2
  have hEX : ∫ ω, X ω ∂P = 0 := hB.integral_eval u
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = u := by
    have h1 := variance_of_integral_eq_zero hXm.aemeasurable hEX
    rw [(hB.hasLaw_eval u).variance_eq, variance_id_gaussianReal] at h1
    rw [← h1]

  let ν : Measure ℝ := volume.restrict (Set.Ioi d)
  let F : Ω → ℝ → ℝ := fun ω a => if a ≤ S ω then 2 * (a - X ω) else 0
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_le measurable_snd (hSm.comp measurable_fst)) ?_
      measurable_const
    exact (measurable_const.mul (measurable_snd.sub (hXm.comp measurable_fst)))
  have hsec : ∀ ω, Integrable (F ω) ν := by
    intro ω
    have e : F ω = (Set.Iic (S ω)).indicator (fun a => 2 * (a - X ω)) := by
      funext a; simp [F, Set.indicator]
    rw [e, integrable_indicator_iff measurableSet_Iic]
    show Integrable _ ((volume.restrict (Set.Ioi d)).restrict (Set.Iic (S ω)))
    rw [Measure.restrict_restrict measurableSet_Iic]
    refine IntegrableOn.mono_set ?_ (show Set.Iic (S ω) ∩ Set.Ioi d ⊆ Set.Icc d (S ω) from
      fun a ha => ⟨ha.2.le, ha.1⟩)
    exact (by fun_prop : Continuous fun a : ℝ => 2 * (a - X ω)).integrableOn_Icc
  have hbound : ∀ ω, ‖∫ a, ‖F ω a‖ ∂ν‖ ≤ 2 * (|S ω| + |X ω|) * |S ω| := by
    intro ω
    have e : (fun a => ‖F ω a‖) = (Set.Iic (S ω)).indicator (fun a => ‖2 * (a - X ω)‖) := by
      funext a; simp only [F, Set.indicator, Set.mem_Iic]; split_ifs <;> simp
    rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
    rcases le_or_gt (S ω) d with h | h
    · rw [Set.Ioc_eq_empty (not_lt.2 h), Measure.restrict_empty, integral_zero_measure,
        norm_zero]
      positivity
    have hC : ∀ a ∈ Set.Ioc d (S ω), ‖‖2 * (a - X ω)‖‖ ≤ 2 * (|S ω| + |X ω|) := by
      intro a ha
      rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_two]
      have h1 : |a| ≤ |S ω| := by
        rw [abs_of_pos (hd.trans_lt ha.1), abs_of_pos (hd.trans_lt h)]; exact ha.2
      have h2 := abs_sub a (X ω)
      nlinarith [abs_nonneg (a - X ω)]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hC
    refine this.trans ?_
    rw [Real.volume_real_Ioc_of_le h.le]
    have : S ω - d ≤ |S ω| := by rw [abs_of_pos (hd.trans_lt h)]; linarith
    have hp : 0 ≤ 2 * (|S ω| + |X ω|) := by positivity
    nlinarith
  have hint2 : Integrable (Function.uncurry F) (P.prod ν) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => hsec ω, ?_⟩
    refine Integrable.mono' (g := fun ω => 3 * S ω ^ 2 + X ω ^ 2)
      ((hS2.const_mul 3).add hX2) ?_ (ae_of_all _ fun ω => ?_)
    · exact (hFm.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
    · refine (hbound ω).trans ?_
      nlinarith [sq_abs (S ω), sq_abs (X ω), abs_nonneg (S ω), abs_nonneg (X ω),
        sq_nonneg (|S ω| - |X ω|)]
  have hIint : Integrable (fun ω => ∫ a, F ω a ∂ν) P := hint2.integral_prod_left
  have hI0 : ∫ ω, ∫ a, F ω a ∂ν ∂P = 0 := by
    rw [integral_integral_swap hint2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    have ha' : 0 < a := hd.trans_lt ha
    have e : (fun ω => F ω a) =
        fun ω => (-2 : ℝ) * Set.indicator {ω | a ≤ maximum W u ω} (fun ω => W u ω - a) ω := by
      funext ω; simp only [F, Set.indicator, Set.mem_setOf_eq, hSdef, hXdef]
      split_ifs <;> ring
    rw [e, integral_const_mul, sym_zero hB hmeas hcont u hu a ha', mul_zero]
  have hpath : (fun ω => (max d (S ω) - X ω) ^ 2) =
      fun ω => (d - X ω) ^ 2 + ∫ a, F ω a ∂ν := funext fun ω => path_id d (S ω) (X ω)
  have hdX : Integrable (fun ω => (d - X ω) ^ 2) P := by
    have : (fun ω => (d - X ω) ^ 2) = fun ω => d ^ 2 - 2 * d * X ω + X ω ^ 2 := by
      funext ω; ring
    rw [this]; exact ((integrable_const _).sub (hXi.const_mul _)).add hX2
  refine ⟨hpath ▸ hdX.add hIint, ?_⟩
  rw [hpath, integral_add hdX hIint, hI0, add_zero]
  have : (fun ω => (d - X ω) ^ 2) = fun ω => d ^ 2 - 2 * d * X ω + X ω ^ 2 := by
    funext ω; ring
  rw [this, integral_add (f := fun ω => d ^ 2 - 2 * d * X ω) (g := fun ω => X ω ^ 2)
      ((integrable_const _).sub (hXi.const_mul _)) hX2,
    integral_sub (f := fun _ => d ^ 2) (g := fun ω => 2 * d * X ω) (integrable_const _)
      (hXi.const_mul _), integral_const_mul, hEX, hEX2]
  simp

end PSRefl


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (fun t => W t ω)) (d : ℝ) (hd : 0 ≤ d) (u : ℝ≥0) :
    Integrable (fun ω => (max d (PeskirShiryaev.UltimateMaximum.maximum W u ω) - W u ω) ^ 2) P ∧
    ∫ ω, (max d (PeskirShiryaev.UltimateMaximum.maximum W u ω) - W u ω) ^ 2 ∂P = d ^ 2 + u :=
  PSRefl.second_moment hW hmeas hcont d hd u
