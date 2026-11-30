-- Prove2me | Definitions.hex_50.hex_6e.Def_BFL_Step
-- name    : BFL_Step
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:04.733319+00:00
-- url     : https://prove2.me/theorems/506ef7c1-d02a-59b8-9a5f-a4a297e4bab1
-- title:
--   Single-client lemmas for the marginal Meyerson rule (batched facility location)
-- statement:
--   Support library for the marginal Meyerson rule of Grandoni–Leonardi–Russo (*Metric Facility Location under Batched Random Order*, §4.1–4.4), at the level of **one client**: a client located at a site $x$ faces a fixed open set $F$ and draws an i.i.d. uniform lottery vector $u=(u^{(j)})_j\in[0,1]^m$, one coordinate per rounded cost level $f_1<\dots<f_m$.
--
--   It collects, with proofs:
--
--   1. the laws: the uniform law on $[0,1]$, the lottery law of one client and of a family of clients are probability measures, and all lottery coordinates are almost surely positive;
--   2. facts about the rounded costs $f(y)\le\hat f(y)<2f(y)$, the levels (distinct powers of two, $\sum_{f_j\le T}f_j\le 2T$), and the nested sets $M_j=\{y:\hat f(y)\le f_j\}$;
--   3. elementary properties of $d(x,A)=\min_{y\in A}d(x,y)$ with $d(x,\emptyset)=\infty$ (monotonicity, triangle inequality, unions);
--   4. properties of one step: $F\subseteq F^+$, a successful level-$j$ lottery leaves an open facility within $\min\{d(x,F),d(x,M_j)\}$, measurability of all events and costs in $u$;
--   5. the exact success, certification and regular-certification probabilities, e.g. $\mathbb P(\text{level } j \text{ succeeds})=p^{(j)}_x$ of (4.1);
--   6. monotonicity of certification in $F$, and the content of Claim 4.10: $0\le\xi^{(j)}_x\le 2d(c,x)$, the characterization of certification by $\xi^{(j)}_x+f_ju^{(j)}\le q_j(F)$, the progress bound $q_j(F^+)\le\xi^{(j)}_x$, and the strict record property $q_j(F^+)<\xi^{(j)}_x+f_ju^{(j)}$ for a finite key and positive lottery.
--
--   **Formalization Note** All statements live in the namespace `BatchedFacilityLocation.Nonuniform.Lib` and use the platform definitions of the mission (Model, Algorithm, Certificates).
-- source:
--   Grandoni, Leonardi, Russo, Metric Facility Location under Batched Random Order, STOC 2027 submission #212, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/212.pdf, Section 4.1 (eqs. 4.1-4.4), Claim 4.10 (p. 20-21)

import Mathlib
import Definitions.hex_ef.hex_f8.Def_BatchedFacilityLocation_Nonuniform_Certificates
open MeasureTheory
open scoped ENNReal
namespace BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {S : Type*} [Fintype S] [MetricSpace S]
instance unif01_prob : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]; simp
instance stepLaw_prob (f : S → ℝ) : IsProbabilityMeasure (stepLaw f) := by
  unfold stepLaw; infer_instance
instance lotteryLaw_prob (f : S → ℝ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (lotteryLaw f ι) := by
  unfold lotteryLaw; infer_instance
private theorem unif01_pos_ae : ∀ᵐ s ∂unif01, 0 < s := by
  rw [ae_iff]
  rw [unif01, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null ?_ (Real.volume_singleton (a := 0))
  intro s hs
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, not_lt, Set.mem_Icc] at hs
  simp only [Set.mem_singleton_iff]; linarith [hs.1, hs.2.1]
theorem stepLaw_pos_ae (f : S → ℝ) : ∀ᵐ u ∂(stepLaw f), ∀ t, 0 < u t := by
  rw [ae_all_iff]
  intro t
  exact (measurePreserving_eval (fun _ : Lev f => unif01) t).quasiMeasurePreserving.ae
    unif01_pos_ae
theorem lotteryLaw_pos_ae (f : S → ℝ) (ι : Type*) [Fintype ι] :
    ∀ᵐ U ∂(lotteryLaw f ι), ∀ i t, 0 < U i t := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : ι => stepLaw f) i).quasiMeasurePreserving.ae
    (stepLaw_pos_ae f)
theorem fhat_pos (f : S → ℝ) (y : S) : 0 < fhat f y := by
  unfold fhat; positivity
theorem le_fhat (f : S → ℝ) (hf : ∀ y, 0 < f y) (y : S) : f y ≤ fhat f y := by
  unfold fhat
  rw [← Real.rpow_intCast]
  calc f y = (2:ℝ) ^ (Real.logb 2 (f y)) := (Real.rpow_logb (by norm_num) (by norm_num) (hf y)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
theorem fhat_lt (f : S → ℝ) (hf : ∀ y, 0 < f y) (y : S) : fhat f y < 2 * f y := by
  unfold fhat
  rw [← Real.rpow_intCast]
  calc (2:ℝ) ^ ((⌈Real.logb 2 (f y)⌉ : ℤ) : ℝ) < (2:ℝ) ^ (Real.logb 2 (f y) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one _)
    _ = 2 * f y := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (hf y)]
        simp; ring
theorem fhat_mem_levels (f : S → ℝ) (y : S) : fhat f y ∈ levels f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ y)
private theorem lev_exists (f : S → ℝ) (t : Lev f) : ∃ y, fhat f y = t := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 t.2
  exact ⟨y, hy⟩
theorem lev_pos (f : S → ℝ) (t : Lev f) : 0 < (t : ℝ) := by
  obtain ⟨y, hy⟩ := lev_exists f t; rw [← hy]; exact fhat_pos f y
theorem lev_pow_two (f : S → ℝ) (t : Lev f) : ∃ k : ℤ, (t : ℝ) = (2 : ℝ) ^ k := by
  obtain ⟨y, hy⟩ := lev_exists f t; exact ⟨_, hy.symm⟩
theorem mem_Mset_fhat (f : S → ℝ) (y : S) : y ∈ Mset f (fhat f y) := by
  simp [Mset]
theorem Mset_nonempty (f : S → ℝ) (t : Lev f) : (Mset f t).Nonempty := by
  obtain ⟨y, hy⟩ := lev_exists f t; exact ⟨y, by rw [← hy]; exact mem_Mset_fhat f y⟩
theorem dset_Mset_ne_top (f : S → ℝ) (x : S) (t : Lev f) : dset x (Mset f t) ≠ ⊤ := by
  unfold dset
  exact Metric.infEDist_ne_top (by exact_mod_cast Mset_nonempty f t)
theorem dset_Mset_eq_infDist (f : S → ℝ) (x : S) (t : Lev f) :
    dset x (Mset f t) = ENNReal.ofReal (Metric.infDist x (Mset f t : Set S)) := by
  rw [Metric.infDist]; exact (ENNReal.ofReal_toReal (dset_Mset_ne_top f x t)).symm
theorem Mset_mono (f : S → ℝ) {t t' : ℝ} (h : t ≤ t') : Mset f t ⊆ Mset f t' := by
  intro y hy; simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; linarith
theorem MsetLt_subset_Mset (f : S → ℝ) (t : ℝ) : MsetLt f t ⊆ Mset f t := by
  intro y hy; simp only [Mset, MsetLt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.le
theorem Mset_subset_MsetLt (f : S → ℝ) {t t' : ℝ} (h : t < t') : Mset f t ⊆ MsetLt f t' := by
  intro y hy; simp only [Mset, MsetLt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  linarith
theorem exists_Mset_univ (f : S → ℝ) [Nonempty S] : ∃ t : Lev f, Mset f t = Finset.univ := by
  have hne : (levels f).Nonempty := ⟨_, fhat_mem_levels f (Classical.arbitrary S)⟩
  refine ⟨⟨(levels f).max' hne, Finset.max'_mem _ _⟩, ?_⟩
  ext y
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Finset.le_max' _ _ (fhat_mem_levels f y)
theorem dset_anti (x : S) {A B : Finset S} (h : A ⊆ B) : dset x B ≤ dset x A :=
  Metric.infEDist_anti (by exact_mod_cast h)
theorem dset_empty (x : S) : dset x (∅ : Finset S) = ⊤ := by
  simp [dset]
theorem dset_le_of_mem (x : S) {A : Finset S} {y : S} (hy : y ∈ A) :
    dset x A ≤ ENNReal.ofReal (dist x y) := by
  rw [← edist_dist]; exact Metric.infEDist_le_edist_of_mem (by exact_mod_cast hy)
theorem dset_le_add (x y : S) (A : Finset S) :
    dset x A ≤ ENNReal.ofReal (dist x y) + dset y A := by
  rw [← edist_dist, add_comm]; exact Metric.infEDist_le_infEDist_add_edist
theorem dset_union (x : S) (A B : Finset S) : dset x (A ∪ B) = min (dset x A) (dset x B) := by
  simp [dset, Finset.coe_union, Metric.infEDist_union]
private theorem dset_pick (tb : TieBreak S) (x : S) (A : Finset S) (hA : A.Nonempty) :
    dset x A = ENNReal.ofReal (dist x (tb.pick A x)) := by
  apply le_antisymm (dset_le_of_mem x (tb.pick_mem A x hA))
  unfold dset
  rw [Metric.le_infEDist]
  intro z hz
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (tb.pick_min A x hA z (by exact_mod_cast hz))
theorem subset_Fplus (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S) (u : Lev f → ℝ) :
    F ⊆ Fplus tb f F x u := Finset.subset_union_left
theorem dset_Fplus_le_of_succeeds (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S)
    (u : Lev f → ℝ) (t : Lev f) (h : succeeds f F x u t) :
    dset x (Fplus tb f F x u) ≤ Delta f F x t := by
  have hne : (F ∪ Mset f t).Nonempty := (Mset_nonempty f t).mono Finset.subset_union_right
  have hmem : tb.pick (F ∪ Mset f t) x ∈ Fplus tb f F x u := by
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨t, by simp [h], rfl⟩
  calc dset x (Fplus tb f F x u) ≤ ENNReal.ofReal (dist x (tb.pick (F ∪ Mset f t) x)) :=
        dset_le_of_mem x hmem
    _ = dset x (F ∪ Mset f t) := (dset_pick tb x _ hne).symm
    _ = Delta f F x t := by rw [dset_union]; rfl
private theorem measurableSet_lotteq (f : S → ℝ) (t : Lev f) (a b : ℝ≥0∞) :
    MeasurableSet {u : Lev f → ℝ | a + ENNReal.ofReal ((t : ℝ) * u t) ≤ b} := by
  apply measurableSet_le
  · exact measurable_const.add (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_pi_apply t)))
  · exact measurable_const
theorem measurableSet_succeeds (f : S → ℝ) (F : Finset S) (x : S) (t : Lev f) :
    MeasurableSet {u : Lev f → ℝ | succeeds f F x u t} :=
  measurableSet_lotteq f t _ _
private theorem measurable_key (f : S → ℝ) (c x : S) (t : Lev f) :
    Measurable (fun u => key f c x u t) := by
  unfold key
  refine Measurable.ite (measurableSet_lotteq f t _ _) ?_ measurable_const
  have : Measurable (fun u : Lev f → ℝ => ENNReal.ofReal ((t : ℝ) * u t)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply t).const_mul _)
  exact measurable_const.add this
theorem measurableSet_certStep (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) :
    MeasurableSet {u : Lev f → ℝ | certStep f c F x u t} := by
  unfold certStep
  exact (measurableSet_lt (measurable_key f c x t) measurable_const).inter
    (measurableSet_le (measurable_key f c x t) measurable_const)
theorem measurableSet_regCertStep (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) :
    MeasurableSet {u : Lev f → ℝ | regCertStep f c F x u t} := by
  unfold regCertStep
  exact (measurableSet_certStep f c F x t).inter
    (measurableSet_le (measurable_key f c x t) measurable_const)
private theorem measurableSet_filter_eq (f : S → ℝ) (P : Lev f → (Lev f → ℝ) → Prop)
    (hP : ∀ t, MeasurableSet {u | P t u}) (T : Finset (Lev f)) :
    MeasurableSet {u | Finset.univ.filter (fun t => P t u) = T} := by
  have : {u | Finset.univ.filter (fun t => P t u) = T} =
      ⋂ t, {u | P t u ↔ t ∈ T} := by
    ext u; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter (fun t => ?_)
  by_cases ht : t ∈ T
  · have e : {u | P t u ↔ t ∈ T} = {u | P t u} := by ext; simp [ht]
    rw [e]; exact hP t
  · have e : {u | P t u ↔ t ∈ T} = {u | P t u}ᶜ := by ext; simp [ht]
    rw [e]; exact (hP t).compl
theorem measurable_Fplus_eq (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S)
    (G : Finset S) : MeasurableSet {u : Lev f → ℝ | Fplus tb f F x u = G} := by
  have : {u : Lev f → ℝ | Fplus tb f F x u = G} =
      ⋃ T ∈ (Finset.univ.filter (fun T : Finset (Lev f) =>
          F ∪ T.image (fun t => tb.pick (F ∪ Mset f t) x) = G)),
        {u | Finset.univ.filter (fun t => succeeds f F x u t) = T} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨T, hT, rfl⟩; exact hT
  rw [this]
  exact Finset.measurableSet_biUnion _ (fun T _ =>
    measurableSet_filter_eq f _ (fun t => measurableSet_succeeds f F x t) T)
private theorem measurable_comp_fibers {α β : Type*} [MeasurableSpace α] [Fintype β]
    (H : α → β) (hH : ∀ b, MeasurableSet {a | H a = b}) (g : β → ℝ≥0∞) :
    Measurable (fun a => g (H a)) := by
  have : (fun a => g (H a)) = fun a => ∑ b, Set.indicator {a | H a = b} (fun _ => g b) a := by
    funext a
    rw [Finset.sum_eq_single (H a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [this]
  exact Finset.measurable_sum _ (fun b _ => measurable_const.indicator (hH b))
theorem measurable_stepCost (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S) :
    Measurable (stepCost tb f F x) := by
  have := measurable_comp_fibers (fun u : Lev f → ℝ => Fplus tb f F x u)
    (measurable_Fplus_eq tb f F x)
    (fun G => (∑ y ∈ G \ F, ENNReal.ofReal (f y)) + dset x G)
  exact this
theorem measurable_Ystep (f : S → ℝ) (c : S) (F : Finset S) (x : S) :
    Measurable (Ystep f c F x) := by
  unfold Ystep
  refine Finset.measurable_sum _ (fun t _ => ?_)
  exact measurable_const.mul (Measurable.ite (measurableSet_certStep f c F x t)
    measurable_const measurable_const)
theorem certStep_anti (f : S → ℝ) (c : S) {F F' : Finset S} (h : F ⊆ F') (x : S)
    (u : Lev f → ℝ) (t : Lev f) : certStep f c F' x u t → certStep f c F x u t := by
  rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (dset_anti c h)⟩
theorem regCertStep_anti (f : S → ℝ) (c : S) {F F' : Finset S} (h : F ⊆ F') (x : S)
    (u : Lev f → ℝ) (t : Lev f) : regCertStep f c F' x u t → regCertStep f c F x u t := by
  rintro ⟨h1, h2⟩; exact ⟨certStep_anti f c h x u t h1, h2⟩
theorem Ystep_anti (f : S → ℝ) (c : S) {F F' : Finset S} (h : F ⊆ F') (x : S)
    (u : Lev f → ℝ) : Ystep f c F' x u ≤ Ystep f c F x u := by
  unfold Ystep
  refine Finset.sum_le_sum (fun t _ => ?_)
  gcongr
  split_ifs with h1 h2 <;> simp
  exact h2 (certStep_anti f c h x u t h1)
private theorem key_lt_top_iff (f : S → ℝ) (c x : S) (u : Lev f → ℝ) (t : Lev f) :
    key f c x u t < ⊤ ↔
      dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t) ≤ dset x (MsetLt f t) := by
  unfold key
  split_ifs with h
  · simp only [h, iff_true]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      (dset_Mset_ne_top f x t).lt_top⟩, ENNReal.ofReal_lt_top⟩
  · simp [h]
private theorem key_eq (f : S → ℝ) (c x : S) (u : Lev f → ℝ) (t : Lev f)
    (h : key f c x u t < ⊤) :
    key f c x u t = ENNReal.ofReal (dist c x) +
      (dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t)) := by
  have h' := (key_lt_top_iff f c x u t).1 h
  unfold key; rw [if_pos h', add_assoc]
theorem certStep_succeeds (f : S → ℝ) (c : S) (F : Finset S) (x : S) (u : Lev f → ℝ)
    (t : Lev f) (h : certStep f c F x u t) : succeeds f F x u t := by
  obtain ⟨h1, h2⟩ := h
  unfold succeeds
  refine le_min ?_ ((key_lt_top_iff f c x u t).1 h1)
  rw [key_eq f c x u t h1] at h2
  have h3 := h2.trans (dset_le_add c x F)
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3
theorem dset_c_Fplus_le (tb : TieBreak S) (f : S → ℝ) (c : S) (F : Finset S) (x : S)
    (u : Lev f → ℝ) (t : Lev f) (h : certStep f c F x u t) :
    dset c (Fplus tb f F x u) ≤ ENNReal.ofReal (dist c x) + dset x (Mset f t) := by
  calc dset c (Fplus tb f F x u) ≤ ENNReal.ofReal (dist c x) + dset x (Fplus tb f F x u) :=
        dset_le_add c x _
    _ ≤ ENNReal.ofReal (dist c x) + dset x (Mset f t) := by
        gcongr
        exact (dset_Fplus_le_of_succeeds tb f F x u t (certStep_succeeds f c F x u t h)).trans
          (min_le_right _ _)
theorem xi_nonneg (f : S → ℝ) (c x : S) (t : Lev f) : 0 ≤ xi f c x t := by
  unfold xi
  have := Metric.infDist_le_infDist_add_dist (x := c) (y := x) (s := (Mset f t : Set S))
  linarith
theorem xi_le (f : S → ℝ) (c x : S) (t : Lev f) : xi f c x t ≤ 2 * dist c x := by
  unfold xi
  have := Metric.infDist_le_infDist_add_dist (x := x) (y := c) (s := (Mset f t : Set S))
  rw [dist_comm x c] at this
  linarith
theorem qexc_anti (f : S → ℝ) (c : S) (t : Lev f) {F F' : Finset S} (h : F ⊆ F') :
    qexc f c t F' ≤ qexc f c t F := by
  unfold qexc; exact tsub_le_tsub_right (dset_anti c h) _
private theorem add_le_iff_le_sub {a b C : ℝ≥0∞} (ha : 0 < a) (hb : b ≠ ⊤) :
    a + b ≤ C ↔ a ≤ C - b := by
  by_cases hbC : b ≤ C
  · exact (ENNReal.le_sub_iff_add_le_right hb hbC).symm
  · push Not at hbC
    rw [tsub_eq_zero_of_le hbC.le]
    constructor
    · intro h; exact absurd (hbC.trans_le (le_add_self.trans h)) (lt_irrefl _)
    · intro h; exact absurd (h.trans_lt ha) (lt_irrefl _)
private theorem key_eq_xi (f : S → ℝ) (c x : S) (u : Lev f → ℝ) (t : Lev f)
    (hu : 0 ≤ u t) (h : key f c x u t < ⊤) :
    key f c x u t = ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) +
      ENNReal.ofReal (Metric.infDist c (Mset f t : Set S)) := by
  rw [key_eq f c x u t h, dset_Mset_eq_infDist]
  have h0 := xi_nonneg f c x t
  have ht := (lev_pos f t).le
  have hm : 0 ≤ (t : ℝ) * u t := by positivity
  rw [← ENNReal.ofReal_add Metric.infDist_nonneg hm,
    ← ENNReal.ofReal_add dist_nonneg (add_nonneg Metric.infDist_nonneg hm),
    ← ENNReal.ofReal_add (by positivity) Metric.infDist_nonneg]
  congr 1; unfold xi; ring
theorem certStep_iff (f : S → ℝ) (hf : ∀ y, 0 < f y) (c x : S) (t : Lev f) (F : Finset S)
    (u : Lev f → ℝ) (hu : 0 < u t) :
    certStep f c F x u t ↔
      key f c x u t < ⊤ ∧ ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) ≤ qexc f c t F := by
  unfold certStep qexc
  refine and_congr_right (fun hk => ?_)
  rw [key_eq_xi f c x u t hu.le hk, dset_Mset_eq_infDist]
  apply add_le_iff_le_sub _ ENNReal.ofReal_ne_top
  have := xi_nonneg f c x t
  have := lev_pos f t
  exact ENNReal.ofReal_pos.2 (by positivity)
theorem regCertStep_iff (f : S → ℝ) (hf : ∀ y, 0 < f y) (c x : S) (t : Lev f) (F : Finset S)
    (u : Lev f → ℝ) (hu : 0 < u t) :
    regCertStep f c F x u t ↔
      key f c x u t < ⊤ ∧ ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) ≤
        min (ENNReal.ofReal (t : ℝ)) (qexc f c t F) := by
  unfold regCertStep
  rw [certStep_iff f hf c x t F u hu, le_min_iff]
  constructor
  · rintro ⟨⟨hk, h1⟩, h2⟩
    refine ⟨hk, ?_, h1⟩
    rw [key_eq_xi f c x u t hu.le hk, dset_Mset_eq_infDist, add_comm (ENNReal.ofReal _)] at h2
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h2
  · rintro ⟨hk, h2, h1⟩
    refine ⟨⟨hk, h1⟩, ?_⟩
    rw [key_eq_xi f c x u t hu.le hk, dset_Mset_eq_infDist, add_comm (ENNReal.ofReal _)]
    exact add_le_add_right h2 _
theorem qexc_Fplus_le (tb : TieBreak S) (f : S → ℝ) (c x : S) (t : Lev f) (F : Finset S)
    (u : Lev f → ℝ) (h : certStep f c F x u t) :
    qexc f c t (Fplus tb f F x u) ≤ ENNReal.ofReal (xi f c x t) := by
  unfold qexc
  have h1 := dset_c_Fplus_le tb f c F x u t h
  rw [dset_Mset_eq_infDist] at h1 ⊢
  calc dset c (Fplus tb f F x u) - ENNReal.ofReal (Metric.infDist c (Mset f t : Set S))
      ≤ ENNReal.ofReal (dist c x) + ENNReal.ofReal (Metric.infDist x (Mset f t : Set S)) -
          ENNReal.ofReal (Metric.infDist c (Mset f t : Set S)) := tsub_le_tsub_right h1 _
    _ = ENNReal.ofReal (xi f c x t) := by
        rw [← ENNReal.ofReal_add dist_nonneg Metric.infDist_nonneg,
          ← ENNReal.ofReal_sub _ Metric.infDist_nonneg]
        rfl
theorem qexc_Fplus_lt (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (c x : S)
    (t : Lev f) (F : Finset S) (u : Lev f → ℝ) (hu : 0 < u t) (hk : key f c x u t < ⊤) :
    qexc f c t (Fplus tb f F x u) < ENNReal.ofReal (xi f c x t + (t : ℝ) * u t) := by
  have hx := xi_nonneg f c x t
  have ht := lev_pos f t
  by_cases h : qexc f c t F < ENNReal.ofReal (xi f c x t + (t : ℝ) * u t)
  · exact (qexc_anti f c t (subset_Fplus tb f F x u)).trans_lt h
  · push Not at h
    have hc := (certStep_iff f hf c x t F u hu).2 ⟨hk, h⟩
    refine (qexc_Fplus_le tb f c x t F u hc).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : 0 < (t : ℝ) * u t := by positivity
    linarith
private theorem sum_pow_two_le (s : Finset ℝ) : ∀ k0 : ℤ, (∀ t ∈ s, t < (2:ℝ) ^ k0) →
    (∀ t ∈ s, ∃ k : ℤ, t = (2:ℝ) ^ k) → ∑ t ∈ s, t ≤ (2:ℝ) ^ k0 := by
  refine Finset.induction_on_max s ?_ ?_
  · intro k0 _ _; simp; positivity
  · intro a s ha ih k0 hlt hpow
    obtain ⟨k, hk⟩ := hpow a (Finset.mem_insert_self _ _)
    have ha_notin : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert ha_notin]
    have h1 : ∑ t ∈ s, t ≤ (2:ℝ) ^ k :=
      ih k (fun t ht => hk ▸ ha t ht) (fun t ht => hpow t (Finset.mem_insert_of_mem ht))
    have hk0 : k < k0 := by
      have := hlt a (Finset.mem_insert_self _ _)
      rw [hk] at this
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
    have h2 : (2:ℝ) ^ (k + 1) ≤ 2 ^ k0 := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num)] at h2
    rw [hk]; linarith
theorem sum_levels_le (f : S → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ T), (t : ℝ) ≤ 2 * T := by
  set s := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ T)
  have e : ∑ t ∈ s, (t : ℝ) = ∑ r ∈ s.image (fun t : Lev f => (t : ℝ)), r := by
    rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
  rw [e]
  set R := s.image (fun t : Lev f => (t : ℝ))
  have hR : ∀ r ∈ R, r ≤ T ∧ ∃ k : ℤ, r = (2:ℝ) ^ k := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨(Finset.mem_filter.1 ht).2, lev_pow_two f t⟩
  rcases R.eq_empty_or_nonempty with h | hne
  · rw [h]; simp; linarith
  · set m := R.max' hne
    have hm := hR m (Finset.max'_mem _ _)
    obtain ⟨km, hkm⟩ := hm.2
    have hle := sum_pow_two_le R (km + 1)
      (fun r hr => by
        have := Finset.le_max' R r hr
        rw [zpow_add_one₀ (by norm_num), ← hkm]
        have : 0 < m := by rw [hkm]; positivity
        linarith)
      (fun r hr => (hR r hr).2)
    rw [zpow_add_one₀ (by norm_num), ← hkm] at hle
    linarith [hm.1]
private theorem unif01_lot (t d m : ℝ≥0∞) (ht0 : t ≠ 0) (htt : t ≠ ⊤) (hd : d ≠ ⊤) :
    unif01 {s : ℝ | d + ENNReal.ofReal (t.toReal * s) ≤ m} = min 1 ((m - d) / t) := by
  have htr : 0 < t.toReal := ENNReal.toReal_pos ht0 htt
  rcases eq_or_ne m ⊤ with rfl | hm
  · have : {s : ℝ | d + ENNReal.ofReal (t.toReal * s) ≤ ⊤} = Set.univ := by ext; simp
    rw [this, measure_univ, ENNReal.top_sub hd, ENNReal.top_div_of_ne_top htt]; simp
  by_cases hdm : d ≤ m
  · set a := (m - d).toReal
    have hmd : m - d ≠ ⊤ := by finiteness
    have e : {s : ℝ | d + ENNReal.ofReal (t.toReal * s) ≤ m} = Set.Iic (a / t.toReal) := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_Iic]
      rw [add_comm, ← ENNReal.le_sub_iff_add_le_right hd hdm,
        ENNReal.ofReal_le_iff_le_toReal hmd, le_div_iff₀ htr, mul_comm]
    rw [e, unif01, Measure.restrict_apply measurableSet_Iic]
    have ha : 0 ≤ a / t.toReal := div_nonneg ENNReal.toReal_nonneg htr.le
    have e2 : Set.Iic (a / t.toReal) ∩ Set.Icc 0 1 = Set.Icc 0 (min (a / t.toReal) 1) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
    rw [e2, Real.volume_Icc, sub_zero, ENNReal.ofReal_min, ENNReal.ofReal_one, min_comm,
      ENNReal.ofReal_div_of_pos htr, ENNReal.ofReal_toReal hmd, ENNReal.ofReal_toReal htt]
  · push Not at hdm
    have : {s : ℝ | d + ENNReal.ofReal (t.toReal * s) ≤ m} = ∅ := by
      ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hdm.trans_le le_self_add
    rw [this, measure_empty, tsub_eq_zero_of_le hdm.le, ENNReal.zero_div, min_eq_right (by simp)]
private theorem lintegral_lot (f : S → ℝ) (t : Lev f) (d m : ℝ≥0∞) (hd : d ≠ ⊤) :
    ∫⁻ u, (if d + ENNReal.ofReal ((t : ℝ) * u t) ≤ m then 1 else 0) ∂(stepLaw f) =
      min 1 ((m - d) / ENNReal.ofReal (t : ℝ)) := by
  have hmeas := measurableSet_lotteq f t d m
  have e : (fun u : Lev f → ℝ => if d + ENNReal.ofReal ((t : ℝ) * u t) ≤ m then (1 : ℝ≥0∞) else 0)
      = {u : Lev f → ℝ | d + ENNReal.ofReal ((t : ℝ) * u t) ≤ m}.indicator 1 := by
    funext u; simp [Set.indicator]
  rw [e, lintegral_indicator_one hmeas]
  have hpre : {u : Lev f → ℝ | d + ENNReal.ofReal ((t : ℝ) * u t) ≤ m} =
      Function.eval t ⁻¹' {s : ℝ | d + ENNReal.ofReal ((t : ℝ) * s) ≤ m} := rfl
  have hms : MeasurableSet {s : ℝ | d + ENNReal.ofReal ((t : ℝ) * s) ≤ m} := by
    have hg : Measurable (fun s : ℝ => d + ENNReal.ofReal ((t : ℝ) * s)) :=
      measurable_const.add (ENNReal.measurable_ofReal.comp (measurable_id.const_mul _))
    exact measurableSet_le hg measurable_const
  have ht := lev_pos f t
  have hmp := measurePreserving_eval (fun _ : Lev f => unif01) t
  unfold stepLaw
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet]
  have := unif01_lot (ENNReal.ofReal (t : ℝ)) d m (by simpa using ht) ENNReal.ofReal_ne_top hd
  rwa [ENNReal.toReal_ofReal ht.le] at this
theorem lintegral_succeeds (f : S → ℝ) (hf : ∀ y, 0 < f y) (F : Finset S) (x : S)
    (t : Lev f) :
    ∫⁻ u, (if succeeds f F x u t then 1 else 0) ∂(stepLaw f) = pLottery f F x t := by
  rw [show pLottery f F x t = min 1 ((min (dset x F) (dset x (MsetLt f t)) - dset x (Mset f t)) /
      ENNReal.ofReal (t : ℝ)) from ?_]
  · refine Eq.trans (lintegral_congr fun u => ?_) (lintegral_lot f t _ _ (dset_Mset_ne_top f x t))
    simp only [succeeds]; congr
  unfold pLottery DeltaPrev Delta
  congr 2
  have hlt : dset x (Mset f t) ≤ dset x (MsetLt f t) := dset_anti x (MsetLt_subset_Mset f t)
  by_cases h : dset x F ≤ dset x (Mset f t)
  · rw [min_eq_left h, min_eq_left (h.trans hlt), tsub_eq_zero_of_le h, tsub_self]
  · push Not at h
    rw [min_eq_right h.le]
private theorem certStep_iff_lot (f : S → ℝ) (c : S) (F : Finset S) (x : S) (u : Lev f → ℝ)
    (t : Lev f) (hu : 0 < u t) :
    certStep f c F x u t ↔ dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t) ≤
      min (dset x (MsetLt f t)) (dset c F - ENNReal.ofReal (dist c x)) := by
  have hpos : 0 < dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t) := by
    have := lev_pos f t
    exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le le_add_self
  rw [le_min_iff, ← key_lt_top_iff f c x u t]
  unfold certStep
  refine and_congr_right (fun hk => ?_)
  rw [key_eq f c x u t hk, add_comm]
  exact add_le_iff_le_sub hpos ENNReal.ofReal_ne_top
theorem lintegral_certStep (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S)
    (t : Lev f) :
    ∫⁻ u, (if certStep f c F x u t then 1 else 0) ∂(stepLaw f) =
      min 1 ((min (dset x (MsetLt f t)) (dset c F - ENNReal.ofReal (dist c x)) -
        dset x (Mset f t)) / ENNReal.ofReal (t : ℝ)) := by
  rw [← lintegral_lot f t _ _ (dset_Mset_ne_top f x t)]
  refine lintegral_congr_ae ?_
  filter_upwards [stepLaw_pos_ae f] with u hu
  simp only [certStep_iff_lot f c F x u t (hu t)]
theorem lintegral_regCertStep (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S)
    (t : Lev f) :
    ∫⁻ u, (if regCertStep f c F x u t then 1 else 0) ∂(stepLaw f) =
      min 1 ((min (min (dset x (MsetLt f t)) (dset c F - ENNReal.ofReal (dist c x)))
          (dset c (Mset f t) + ENNReal.ofReal (t : ℝ) - ENNReal.ofReal (dist c x)) -
        dset x (Mset f t)) / ENNReal.ofReal (t : ℝ)) := by
  rw [← lintegral_lot f t _ _ (dset_Mset_ne_top f x t)]
  refine lintegral_congr_ae ?_
  filter_upwards [stepLaw_pos_ae f] with u hu
  have hpos : 0 < dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t) := by
    have := lev_pos f t
    exact (ENNReal.ofReal_pos.2 (by have := hu t; positivity)).trans_le le_add_self
  have hiff : regCertStep f c F x u t ↔ dset x (Mset f t) + ENNReal.ofReal ((t : ℝ) * u t) ≤
      min (min (dset x (MsetLt f t)) (dset c F - ENNReal.ofReal (dist c x)))
        (dset c (Mset f t) + ENNReal.ofReal (t : ℝ) - ENNReal.ofReal (dist c x)) := by
    unfold regCertStep
    rw [certStep_iff_lot f c F x u t (hu t)]
    constructor
    · rintro ⟨hc, hk2⟩
      have hk : key f c x u t < ⊤ := (key_lt_top_iff f c x u t).2 (le_min_iff.1 hc).1
      rw [key_eq f c x u t hk, add_comm] at hk2
      exact le_min hc ((add_le_iff_le_sub hpos ENNReal.ofReal_ne_top).1 hk2)
    · intro h
      have hc := (le_min_iff.1 h).1
      have hk : key f c x u t < ⊤ := (key_lt_top_iff f c x u t).2 (le_min_iff.1 hc).1
      refine ⟨hc, ?_⟩
      rw [key_eq f c x u t hk, add_comm]
      exact (add_le_iff_le_sub hpos ENNReal.ofReal_ne_top).2 (le_min_iff.1 h).2
  simp only [hiff]
end
end BatchedFacilityLocation.Nonuniform.Lib


