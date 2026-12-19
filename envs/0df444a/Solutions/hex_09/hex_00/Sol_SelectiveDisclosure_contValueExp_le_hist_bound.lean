-- Prove2me | solution 1 for SelectiveDisclosure.contValueExp_le_hist_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:22.689696+00:00
-- url     : https://prove2.me/submissions/649a0acb-3009-49f2-a185-ffdfabeb8f32

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU
universe u v


/-! Expectation calculus for `expect` (countably supported laws, bounded integrands). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open scoped ENNReal

variable {X Y : Type*}

/-- bounded real function -/
def Bdd (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

theorem pmf_tsum_toReal (q : PMF X) : ∑' x, (q x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top q x), q.tsum_coe, ENNReal.toReal_one]

theorem pmf_summable_toReal (q : PMF X) : Summable fun x => (q x).toReal :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_mul (q : PMF X) {f : X → ℝ} (hf : Bdd f) :
    Summable fun x => (q x).toReal * f x := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((pmf_summable_toReal q).mul_right C) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC x) ENNReal.toReal_nonneg

theorem expect_pure (x : X) (f : X → ℝ) : expect (PMF.pure x) f = f x := by
  unfold expect
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [PMF.pure_apply, hy]

theorem expect_const (q : PMF X) (c : ℝ) : expect q (fun _ => c) = c := by
  unfold expect
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

theorem expect_add (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    expect q (fun x => f x + g x) = expect q f + expect q g := by
  unfold expect
  simp only [mul_add]
  exact (summable_mul q hf).tsum_add (summable_mul q hg)

theorem expect_smul (q : PMF X) (c : ℝ) (f : X → ℝ) :
    expect q (fun x => c * f x) = c * expect q f := by
  unfold expect
  rw [← tsum_mul_left]; congr 1; ext x; ring

theorem expect_mono (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g)
    (hfg : ∀ x, q x ≠ 0 → f x ≤ g x) : expect q f ≤ expect q g := by
  unfold expect
  refine (summable_mul q hf).tsum_le_tsum (fun x => ?_) (summable_mul q hg)
  by_cases hx : q x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hfg x hx) ENNReal.toReal_nonneg

theorem expect_congr (q : PMF X) {f g : X → ℝ} (hfg : ∀ x, q x ≠ 0 → f x = g x) :
    expect q f = expect q g := by
  unfold expect
  congr 1; ext x
  by_cases hx : q x = 0
  · simp [hx]
  · rw [hfg x hx]

theorem abs_expect_le (q : PMF X) {f : X → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |expect q f| ≤ C := by
  have hf : Bdd f := ⟨C, hC⟩
  have h1 : expect q f ≤ C := by
    rw [← expect_const q C]
    exact expect_mono q hf ⟨|C|, fun _ => le_abs_self _ |>.trans (by rw [abs_abs])⟩
      (fun x _ => (le_abs_self _).trans (hC x))
  have h2 : -C ≤ expect q f := by
    rw [← expect_const q (-C)]
    exact expect_mono q ⟨|C|, fun _ => by rw [abs_neg]⟩ hf
      (fun x _ => by have := hC x; rw [abs_le] at this; linarith)
  exact abs_le.2 ⟨h2, h1⟩

theorem bdd_expect {Z : Type*} (g : Z → PMF X) {f : X → ℝ} (hf : Bdd f) :
    Bdd fun z => expect (g z) f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun z => abs_expect_le (g z) hC⟩

theorem expect_bind (q : PMF X) (g : X → PMF Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.bind g) f = expect q (fun x => expect (g x) f) := by
  obtain ⟨C, hC⟩ := hf
  unfold expect
  -- the double series
  set F : X → Y → ℝ := fun x y => (q x).toReal * ((g x y).toReal * f y) with hF
  have hsumE : ∑' p : X × Y, q p.1 * g p.1 p.2 = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hsumR : Summable fun p : X × Y => (q p.1 * g p.1 p.2).toReal :=
    ENNReal.summable_toReal (by rw [hsumE]; exact ENNReal.one_ne_top)
  have hsumF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (hsumR.mul_right C) fun p => ?_
    simp only [Function.uncurry, hF, Real.norm_eq_abs, ENNReal.toReal_mul]
    rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (hC p.2) (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  have hbind : ∀ y, ((q.bind g) y).toReal = ∑' x, (q x).toReal * (g x y).toReal := by
    intro y
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul]
    · intro x; exact ENNReal.mul_ne_top (PMF.apply_ne_top q x) (PMF.apply_ne_top (g x) y)
  calc ∑' y, ((q.bind g) y).toReal * f y = ∑' y, ∑' x, F x y := by
        congr 1; ext y; rw [hbind, ← tsum_mul_right]; congr 1; ext x; simp only [hF]; ring
    _ = ∑' x, ∑' y, F x y := hsumF.tsum_comm
    _ = ∑' x, (q x).toReal * ∑' y, (g x y).toReal * f y := by
        congr 1; ext x; simp only [hF]; rw [tsum_mul_left]

theorem expect_map (q : PMF X) (φ : X → Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.map φ) f = expect q (f ∘ φ) := by
  rw [PMF.map, expect_bind q _ hf]
  congr 1; ext x; simp [expect_pure]

theorem expect_fintype {Z : Type*} [Fintype Z] (q : PMF Z) (f : Z → ℝ) :
    expect q f = ∑ z, (q z).toReal * f z := by
  unfold expect; rw [tsum_fintype]

end Infra

end SelectiveDisclosure


/-! CPS measure helpers and list lemmas about `disclosed`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### The CPS as a measure on the power set -/

/-- every set of plays is measurable -/
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤

attribute [local instance] measPlay

theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top

/-- `ν B` as a measure. -/
noncomputable def cpsM {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) : Measure (Play Θ) :=
  Measure.ofMeasurable (fun s _ => ν B s) (hν.empty B hB hne)
    (fun f _ hd => hν.iUnion B hB hne f (fun i j hij => hd hij))

theorem cpsM_apply {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (s : Set (Play Θ)) :
    cpsM hν B hB hne s = ν B s :=
  Measure.ofMeasurable_apply s (mset s)

theorem cps_union {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : Disjoint X Y) : ν B (X ∪ Y) = ν B X + ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_union hXY (mset Y)

theorem cps_mono {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : X ⊆ Y) : ν B X ≤ ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_mono hXY

theorem cps_le_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (X : Set (Play Θ)) :
    ν B X ≤ 1 := by
  rw [← hν.univ B hB hne]; exact cps_mono hν hB hne (Set.subset_univ X)

theorem cps_eq_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {C : Set (Play Θ)}
    (hBC : B ⊆ C) : ν B C = 1 :=
  le_antisymm (cps_le_one hν hB hne C) (hν.supported B hB hne ▸ cps_mono hν hB hne hBC)

theorem cps_inter {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (C : Set (Play Θ)) :
    ν B C = ν B (C ∩ B) := by
  have h1 : ν B (C ∩ Bᶜ) = 0 := by
    have h2 : ν B (B ∪ (C ∩ Bᶜ)) = ν B B + ν B (C ∩ Bᶜ) :=
      cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have h3 : ν B (B ∪ (C ∩ Bᶜ)) ≤ 1 := cps_le_one hν hB hne _
    rw [h2, hν.supported B hB hne] at h3
    have h4 : ν B (C ∩ Bᶜ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
    by_contra hc
    have : 1 < 1 + ν B (C ∩ Bᶜ) := ENNReal.lt_add_right ENNReal.one_ne_top hc
    exact absurd h3 (not_le.2 this)
  conv_lhs => rw [← Set.inter_union_compl C B]
  rw [cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2), h1, add_zero]

/-! ### Lists -/

theorem length_disclosed (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (List.length_zipIdx).le

theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)

theorem disclosed_eq_of_length {hs : Hist Θ} {D : Finset ℕ}
    (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons y rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h
    have hall := List.length_filter_eq_length_iff.1 (h.trans List.length_zipIdx.symm)
    have hf := List.filter_eq_self.2 hall
    refine ⟨?_, ?_⟩
    · simp only [disclosed, hf, List.zipIdx_map_fst]
    · intro i hi
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have hmem : (rest[j]'(by omega), 1 + j) ∈ rest.zipIdx 1 := by
        rw [List.mk_add_mem_zipIdx_iff_getElem?]; simp
      simpa using hall _ hmem

/-! ### Positivity -/

theorem pmf_toReal_pos {X : Type*} (q : PMF X) {x : X} (hx : q x ≠ 0) : 0 < (q x).toReal :=
  ENNReal.toReal_pos hx (PMF.apply_ne_top q x)

theorem naiveLik_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < naiveLik E h θ := by
  unfold naiveLik Environment.π0
  refine mul_pos (pmf_toReal_pos _ (E.prior_pos θ)) (List.prod_pos ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact pmf_toReal_pos _ (hh x hx)

theorem naiveLik_nonneg (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  refine mul_nonneg ENNReal.toReal_nonneg (List.prod_nonneg ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact ENNReal.toReal_nonneg


end Infra

end SelectiveDisclosure


/-! The play law of a sender strategy, and the identification of `ν(· | Ω)` with it. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Support of `addRun` -/

theorem prefix_append_unique {l hs : Hist Θ} {a b : Experiment Θ × ℕ}
    (ha : l ++ [a] <+: hs) (hb : l ++ [b] <+: hs) : a = b := by
  have h2 : l ++ [a] = l ++ [b] := by
    have hl : (l ++ [a]).length = (l ++ [b]).length := by simp
    rcases List.prefix_of_prefix_length_le ha hb hl.le with h
    exact h.eq_of_length hl
  simpa using h2

theorem addRun_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h hs : Hist Θ), σs.addRun θ t m h hs ≠ 0 →
      h <+: hs ∧ hs.length ≤ h.length + m ∧
        ((∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ x ∈ hs, x.1 θ x.2 ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro h hs hne
    simp only [SenderStrategy.addRun, PMF.pure_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hne
    subst hne
    exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
  | succ m ih =>
    intro h hs hne
    simp only [SenderStrategy.addRun] at hne
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hne
    obtain ⟨o, ho, hs'⟩ := hne
    cases o with
    | none =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'
      subst hs'
      exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
    | some σ =>
      simp only [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s, hs1, hs2⟩ := hs'
      obtain ⟨h1, h2, h3⟩ := ih _ _ ((PMF.mem_support_iff _ _).1 hs2)
      refine ⟨(List.prefix_append h [(σ, s)]).trans h1, by simp at h2; omega, fun hh => h3 ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hh x hx
      · exact (PMF.mem_support_iff _ _).1 hs1

theorem addRun_self (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h : Hist Θ) :
    σs.addRun θ t (m + 1) h h = σs.next t h none := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single none]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) h = 0 := by
        intro s
        by_contra hc
        have := (addRun_support σs θ t m _ _ hc).1.length_le
        simp at this
      simp [this]

theorem addRun_step (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h hs : Hist Θ)
    (x : Experiment Θ × ℕ) (hx : h ++ [x] <+: hs) :
    σs.addRun θ t (m + 1) h hs =
      σs.next t h (some x.1) * x.1 θ x.2 * σs.addRun θ t m (h ++ [x]) hs := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single (some x.1)]
  · simp only
    rw [PMF.bind_apply, tsum_eq_single x.2]
    · rw [mul_assoc]
    · intro s hs'
      have : σs.addRun θ t m (h ++ [(x.1, s)]) hs = 0 := by
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact hs' (by rw [← this])
      rw [this, mul_zero]
  · intro o ho
    cases o with
    | none =>
      simp only [PMF.pure_apply]
      have : hs ≠ h := by
        intro he; have := hx.length_le; rw [he] at this; simp at this
      simp [this]
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) hs = 0 := by
        intro s
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact ho (by rw [← this])
      simp [this]

/-! ### Node sets -/

theorem nodeSet_eq_discSet' (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1) :
    nodeSet p θ t h = discSet p θ t h := by
  ext P
  constructor
  · rintro ⟨hF, hθ, ht, hpre⟩
    refine ⟨hF, hθ, ht, (hpre.eq_of_length_le ?_).symm⟩
    have := hF.2.2.1; rw [ht] at this; omega
  · rintro ⟨hF, hθ, ht, hhs⟩
    exact ⟨hF, hθ, ht, hhs ▸ List.prefix_refl _⟩

theorem leafSet_eq_singleton {p : PMF ℕ} {P : Play Θ} (hP : Feasible p P) :
    leafSet p P.θ P.t P.hs P.D = {P} := by
  ext Q
  simp only [leafSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    cases P; cases Q; simp_all
  · rintro rfl; exact ⟨hP, rfl, rfl, rfl, rfl⟩

theorem prefix_take_succ {h hs : Hist Θ} (hpre : h <+: hs) (hlt : h.length < hs.length) :
    h ++ [hs[h.length]] <+: hs := by
  have h1 : h = hs.take h.length := (List.prefix_iff_eq_take.1 hpre)
  have h2 : hs.take (h.length + 1) = hs.take h.length ++ [hs[h.length]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
  rw [← h1] at h2
  rw [← h2]
  exact List.take_prefix _ _

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem node_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h : Hist Θ), h ≠ [] → h.length + m = t + 1 → ∀ P ∈ nodeSet p θ t h,
      ν (nodeSet p θ t h) {P} = σs.addRun θ t m h P.hs * σs.disclose t P.hs P.D := by
  intro m
  induction m with
  | zero =>
    intro h hne hlen P hP
    have hPhs : P.hs = h := by
      obtain ⟨hF, hθ, ht, hpre⟩ := hP
      refine (hpre.eq_of_length_le ?_).symm
      have := hF.2.2.1; rw [ht] at this; omega
    rw [nodeSet_eq_discSet' p θ t h (by omega)] at hP ⊢
    have hl : leafSet p θ t h P.D = {P} := by
      have := leafSet_eq_singleton hP.1; rwa [hP.2.1, hP.2.2.1, hPhs] at this
    rw [← hl, hind.disc θ t h P.D ⟨P, hP⟩, hPhs]
    simp [SenderStrategy.addRun]
  | succ m ih =>
    intro h hne hlen P hP
    obtain ⟨hF, hθ, ht, hpre⟩ := hP
    have hPmem : P ∈ nodeSet p θ t h := ⟨hF, hθ, ht, hpre⟩
    have hsub : nodeSet p θ t h ⊆ feasibleSet p := fun Q hQ => hQ.1
    by_cases hPh : P.hs = h
    · have hPd : P ∈ discSet p θ t h := ⟨hF, hθ, ht, hPh⟩
      have hds : discSet p θ t h ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2 ▸ List.prefix_refl _⟩
      have hc := hν.chain {P} (discSet p θ t h) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPd) hds hsub ⟨P, hPd⟩
      have hl : leafSet p θ t h P.D = {P} := by
        have := leafSet_eq_singleton hF; rwa [hθ, ht, hPh] at this
      rw [← hc, ← hl, hind.disc θ t h P.D ⟨P, hPd⟩,
        hind.stop θ t h hne (by omega) ⟨P, hPmem⟩, hPh, addRun_self, mul_comm]
    · have hlt : h.length < P.hs.length := by
        rcases Nat.lt_or_ge h.length P.hs.length with h1 | h1
        · exact h1
        · exact absurd (hpre.eq_of_length_le h1).symm hPh
      set x := P.hs[h.length] with hx
      have hpx := prefix_take_succ hpre hlt
      have hPx : P ∈ nodeSet p θ t (h ++ [x]) := ⟨hF, hθ, ht, hpx⟩
      have hns : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
      have hc := hν.chain {P} (nodeSet p θ t (h ++ [x])) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPx) hns hsub ⟨P, hPx⟩
      have hexp := hind.exp θ t h x.1 x.2 hne (by omega) ⟨P, hPmem⟩
      rw [← hc, ih (h ++ [x]) (by simp) (by simp; omega) P hPx, hexp,
        addRun_step σs θ t m h P.hs x hpx]
      ring

/-! ### The play law -/

/-- The law of the whole play `(θ, t, hs, D)` under the strategy `σs`. -/
noncomputable def playLaw (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    PMF (Play Θ) :=
  E.prior.bind fun θ => p.bind fun t => (σs.fullHistLaw θ t).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)

theorem bind_apply_key {α β : Type*} (q : PMF α) (f : α → PMF β) (key : β → α)
    (hkey : ∀ a, ∀ b ∈ (f a).support, key b = a) (b : β) :
    (q.bind f) b = q (key b) * f (key b) b := by
  rw [PMF.bind_apply, tsum_eq_single (key b)]
  intro a ha
  have : f a b = 0 := by
    by_contra hc
    exact ha (hkey a b ((PMF.mem_support_iff _ _).2 hc)).symm
  rw [this, mul_zero]

theorem fullHistLaw_cons (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) (rest : Hist Θ) :
    σs.fullHistLaw θ t (x0 :: rest) =
      σs.init x0.1 * x0.1 θ x0.2 * σs.addRun θ t t [x0] (x0 :: rest) := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply, tsum_eq_single x0.1]
  · rw [PMF.bind_apply, tsum_eq_single x0.2, mul_assoc]
    intro s hs
    have : σs.addRun θ t t [(x0.1, s)] (x0 :: rest) = 0 := by
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hs (by rw [← this])
    rw [this, mul_zero]
  · intro σ hσ
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ, s)] (x0 :: rest) = 0 := by
      intro s
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hσ (by rw [← this])
    simp [this]

theorem fullHistLaw_nil (θ : Θ) (t : ℕ) : σs.fullHistLaw θ t [] = 0 := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply]
  have : ∀ σ₀ : Experiment Θ, (σ₀ θ).bind (fun s₀ => σs.addRun θ t t [(σ₀, s₀)]) [] = 0 := by
    intro σ₀
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ₀, s)] [] = 0 := by
      intro s; by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1.length_le
      simp at this
    simp [this]
  simp [this]

theorem playLaw_apply (P : Play Θ) :
    playLaw E p σs P =
      E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs * σs.disclose P.t P.hs P.D := by
  unfold playLaw
  rw [bind_apply_key _ _ (fun Q => Q.θ)]
  · rw [bind_apply_key _ _ (fun Q => Q.t)]
    · rw [bind_apply_key _ _ (fun Q => Q.hs)]
      · rw [PMF.map_apply, tsum_eq_single P.D]
        · simp only [ite_true]; ring
        · intro D hD; simp only [ite_eq_right_iff]; intro hP; exact absurd (by rw [hP]) hD
      · intro hs Q hQ
        simp only [PMF.support_map, Set.mem_image] at hQ
        obtain ⟨D, _, rfl⟩ := hQ; rfl
    · intro t Q hQ
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
      obtain ⟨hs, _, D, _, rfl⟩ := hQ; rfl
  · intro θ Q hQ
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
    obtain ⟨t, _, hs, _, D, _, rfl⟩ := hQ; rfl

attribute [local instance] measPlay

theorem root_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : Feasible p P) : ν (feasibleSet p) {P} = playLaw E p σs P := by
  obtain ⟨θ, t, hs, D⟩ := P
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  simp only at hpt hne hlen hpos hD
  obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hPf : Feasible p (⟨θ, t, x0 :: rest, D⟩ : Play Θ) := ⟨hpt, hne, hlen, hpos, hD⟩
  have hP1 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [x0] :=
    ⟨hPf, rfl, rfl, by simp⟩
  have hP0 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [] :=
    ⟨hPf, rfl, rfl, List.nil_prefix⟩
  have hs10 : nodeSet p θ t [x0] ⊆ nodeSet p θ t [] :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, List.nil_prefix⟩
  have hs0 : nodeSet p θ t [] ⊆ feasibleSet p := fun Q hQ => hQ.1
  have c1 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t [x0]) (nodeSet p θ t [])
    (Set.singleton_subset_iff.2 hP1) hs10 hs0 ⟨_, hP1⟩
  have c2 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t []) (feasibleSet p)
    (Set.singleton_subset_iff.2 hP0) hs0 subset_rfl ⟨_, hP0⟩
  have hn := node_singleton hν hind θ t t [x0] (by simp) (by simp; omega) _ hP1
  have hi := hind.init θ t x0.1 x0.2 ⟨_, hP0⟩
  rw [show ((x0.1, x0.2) : Experiment Θ × ℕ) = x0 from rfl] at hi
  rw [← c2, ← c1, hn, hi, hind.root, playLaw_apply, fullHistLaw_cons]
  simp only
  ring

theorem playLaw_feasible (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : playLaw E p σs P ≠ 0) : Feasible p P := by
  rw [playLaw_apply] at hP
  have h1 : E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs ≠ 0 := left_ne_zero_of_mul hP
  have hdisc : σs.disclose P.t P.hs P.D ≠ 0 := right_ne_zero_of_mul hP
  have hfh : σs.fullHistLaw P.θ P.t P.hs ≠ 0 := right_ne_zero_of_mul h1
  have hpt : p P.t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  obtain ⟨θ, t, hs, D⟩ := P
  simp only at hdisc hfh hpt ⊢
  cases hs with
  | nil => exact absurd (fullHistLaw_nil θ t) hfh
  | cons x0 rest =>
    rw [fullHistLaw_cons] at hfh
    have hx0 : x0.1 θ x0.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hfh)
    obtain ⟨_, hlen, hpos⟩ := addRun_support σs θ t t _ _ (right_ne_zero_of_mul hfh)
    have hpos' := hpos (by simp [hx0])
    simp only [List.length_cons, List.length_nil] at hlen
    have hfe : Feasible p (⟨θ, t, x0 :: rest, ∅⟩ : Play Θ) :=
      ⟨hpt, by simp, by simp; omega, hpos', by simp⟩
    refine ⟨hpt, by simp, by simp; omega, hpos', ?_⟩
    by_contra hD
    have hdn : (discSet p θ t (x0 :: rest)).Nonempty := ⟨_, hfe, rfl, rfl, rfl⟩
    have hle : leafSet p θ t (x0 :: rest) D = ∅ := by
      ext Q; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hQ, -, -, h3, h4⟩
      exact hD (h3 ▸ h4 ▸ hQ.2.2.2.2)
    have := hind.disc θ t (x0 :: rest) D hdn
    rw [hle, hν.empty _ (fun Q hQ => hQ.1) hdn] at this
    exact hdisc this.symm

theorem feasible_nonempty (E : Environment Θ A) (p : PMF ℕ) :
    (feasibleSet p : Set (Play Θ)).Nonempty := by
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  obtain ⟨θ, -⟩ := E.prior.support_nonempty
  exact ⟨⟨θ, t, [(fun _ => PMF.pure 0, 0)], ∅⟩, ht, by simp, by simp, by simp, by simp⟩

theorem nu_root_apply (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (S : Set (Play Θ)) :
    ν (feasibleSet p) S = (playLaw E p σs).toOuterMeasure S := by
  have hΩ := feasible_nonempty E p
  set μ := cpsM hν (feasibleSet p) subset_rfl hΩ with hμ
  set T := (playLaw E p σs).support with hT
  have hTc : T.Countable := PMF.support_countable _
  have hST : ∀ S : Set (Play Θ), μ (S ∩ T) = (playLaw E p σs).toOuterMeasure (S ∩ T) := by
    intro S
    conv_lhs => rw [← Set.biUnion_of_singleton (S ∩ T)]
    rw [measure_biUnion (hTc.mono Set.inter_subset_right)
      (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy) (fun _ _ => mset _)]
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype (S ∩ T) (playLaw E p σs)]
    congr 1; ext x
    rw [hμ, cpsM_apply]
    exact root_singleton hν hind (playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 x.2.2))
  have hT1 : μ T = 1 := by
    have := hST Set.univ
    rw [Set.univ_inter] at this
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff]
  have huniv : μ Set.univ = 1 := by rw [hμ, cpsM_apply, hν.univ _ subset_rfl hΩ]
  have hTc0 : μ Tᶜ = 0 := by
    rw [measure_compl (mset T) (by rw [hT1]; exact ENNReal.one_ne_top), huniv, hT1, tsub_self]
  rw [← cpsM_apply hν subset_rfl hΩ S, ← hμ, ← measure_inter_add_diff S (mset T), hST,
    PMF.toOuterMeasure_apply_inter_support]
  have : μ (S \ T) = 0 := measure_mono_null (fun x hx => hx.2) hTc0
  rw [this, add_zero]

theorem recvLaw_eq (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    σs.recvLaw θ t = (σs.fullHistLaw θ t).bind (σs.contDisc t) := by
  unfold SenderStrategy.recvLaw SenderStrategy.fullHistLaw SenderStrategy.contExp
  simp only [PMF.bind_bind, List.length_singleton, Nat.add_sub_cancel]

theorem playLaw_map (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    (playLaw E p σs).map (fun P => (P.θ, disclosed P.hs P.D)) =
      E.prior.bind (fun θ => (p.bind fun t => σs.recvLaw θ t).map fun h => (θ, h)) := by
  unfold playLaw
  simp only [PMF.map_bind, PMF.map_comp, recvLaw_eq, SenderStrategy.contDisc]
  rfl

theorem nu_recv_theta (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    ν (feasibleSet p) (recvInfo p h ∩ {P | P.θ = θ}) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  rw [nu_root_apply hν hind, ← PMF.toOuterMeasure_apply_inter_support]
  have hset : (recvInfo p h ∩ {P | P.θ = θ}) ∩ (playLaw E p σs).support =
      ((fun P : Play Θ => (P.θ, disclosed P.hs P.D)) ⁻¹' {(θ, h)}) ∩ (playLaw E p σs).support := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩
      exact ⟨⟨⟨playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 h3), h1⟩, h2⟩, h3⟩
  rw [hset, PMF.toOuterMeasure_apply_inter_support, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton, playLaw_map,
    bind_apply_key _ _ Prod.fst]
  · simp only
    rw [PMF.map_apply, tsum_eq_single h]
    · simp [PMF.bind_apply]
    · intro b hb
      split_ifs with he
      · exact absurd (congrArg Prod.snd he) (Ne.symm hb)
      · rfl
  · intro θ' x hx
    simp only [PMF.support_map, Set.mem_image] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl

/-- On-path Bayes rule in `ℝ≥0∞`. -/
theorem recv_bayes (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ)
    (hR : (recvInfo p h).Nonempty) (θ : Θ) :
    ν (recvInfo p h) {P | P.θ = θ} * ν (feasibleSet p) (recvInfo p h) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  rw [← nu_recv_theta hν hind h θ, cps_inter hν hRs hR,
    hν.chain _ (recvInfo p h) (feasibleSet p) Set.inter_subset_right hRs subset_rfl hR,
    Set.inter_comm]

/-- Total mass of the receiver's information set. -/
theorem nu_recv (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) :
    ν (feasibleSet p) (recvInfo p h) = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hΩ := feasible_nonempty E p
  simp only [← nu_recv_theta hν hind h]
  rw [← cpsM_apply hν subset_rfl hΩ]
  simp only [← cpsM_apply hν subset_rfl hΩ]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.2.symm.trans h2.2)) (fun _ _ => mset _)]
  congr 1
  ext P; simp

end Infra

end SelectiveDisclosure


/-! The distribution of the receiver's posterior is Bayes plausible; PEBE payoffs are at most `V̄`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Discrete integrals -/

theorem measurable_indicator_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) (f : α → ℝ) :
    Measurable (S.indicator f) := by
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U
  · have : S.indicator f ⁻¹' U = (S ∩ (S.indicator f ⁻¹' U)) ∪ Sᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, Set.indicator_of_notMem hx, h0]
    rw [this]
    exact ((hS.mono Set.inter_subset_left).measurableSet).union hS.measurableSet.compl
  · have : S.indicator f ⁻¹' U ⊆ S := by
      intro x hx
      by_contra hxs
      simp only [Set.mem_preimage, Set.indicator_of_notMem hxs] at hx
      exact h0 hx
    exact (hS.mono this).measurableSet

theorem integrable_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : Integrable f q.toMeasure := by
  obtain ⟨C, hC⟩ := hf
  have hae : f =ᵐ[q.toMeasure] q.support.indicator f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := q.supportᶜ) ?_ ?_
    · intro x hx
      by_contra hxs
      simp only [Set.mem_compl_iff, not_not] at hxs
      exact hx (by rw [Set.indicator_of_mem hxs])
    · rw [PMF.toMeasure_apply_eq_zero_iff q q.support_countable.measurableSet.compl]
      exact disjoint_compl_right
  have hm : AEStronglyMeasurable f q.toMeasure :=
    ⟨_, (measurable_indicator_countable q.support_countable f).stronglyMeasurable, hae⟩
  exact Integrable.of_bound hm C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integral_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : ∫ a, f a ∂q.toMeasure = expect q f := by
  rw [PMF.integral_eq_tsum q f (integrable_pmf q hf)]
  rfl

/-! ### Receiver best replies -/

variable (E : Environment Θ A)

theorem astar_nonempty [Nonempty A] (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (E.recvPayoff π) Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩

theorem us_le_uBar {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.us a ≤ E.uBar π :=
  le_csSup ((Set.toFinite _).image _ |>.bddAbove) ⟨a, ha, rfl⟩

theorem uBar_mem [Nonempty A] (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π := by
  have hne : (E.us '' E.Astar π).Nonempty := (astar_nonempty E π).image _
  obtain ⟨a, ha, h⟩ := hne.csSup_mem ((Set.toFinite _).image E.us)
  exact ⟨a, ha, h⟩

/-- the bound `Σ_a |uˢ(a)|` on sender payoffs -/
noncomputable def usBound : ℝ := ∑ a, |E.us a|

theorem abs_us_le (a : A) : |E.us a| ≤ usBound E :=
  Finset.single_le_sum (f := fun a => |E.us a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)

theorem abs_uBar_le [Nonempty A] (π : Θ → ℝ) : |E.uBar π| ≤ usBound E := by
  obtain ⟨a, _, ha⟩ := uBar_mem E π; rw [← ha]; exact abs_us_le E a

theorem abs_recvValue_le (α : ReceiverStrategy Θ A) (h : Hist Θ) :
    |recvValue E α h| ≤ usBound E := by
  unfold recvValue usBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have : (α h a).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  nlinarith [abs_nonneg (E.us a)]

theorem bdd_recvValue (α : ReceiverStrategy Θ A) : Bdd (recvValue E α) :=
  ⟨_, abs_recvValue_le E α⟩

theorem pmf_fintype_sum_toReal {Z : Type*} [Fintype Z] (q : PMF Z) : ∑ z, (q z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top q z)]
  have : ∑ z, q z = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional Z)]; exact q.tsum_coe
  rw [this, ENNReal.toReal_one]

theorem recvValue_le_uBar (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : recvValue E α h ≤ E.uBar π := by
  unfold recvValue
  calc ∑ a, (α h a).toReal * E.us a ≤ ∑ a, (α h a).toReal * E.uBar π := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (us_le_uBar E (hα a ha)) ENNReal.toReal_nonneg
    _ = E.uBar π := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

theorem uLow_le_recvValue [Nonempty A] (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : E.uLow π ≤ recvValue E α h := by
  unfold recvValue
  calc E.uLow π = ∑ a, (α h a).toReal * E.uLow π := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
    _ ≤ ∑ a, (α h a).toReal * E.us a := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left
            (csInf_le ((Set.toFinite _).image _ |>.bddBelow) ⟨a, hα a ha, rfl⟩)
            ENNReal.toReal_nonneg

/-! ### The law of the receiver's information set -/

/-- The law of the receiver's information set. -/
noncomputable def recvMarg (p : PMF ℕ) (σs : SenderStrategy Θ) : PMF (Hist Θ) :=
  E.prior.bind fun θ => p.bind fun t => σs.recvLaw θ t

theorem senderPayoff_eq (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    senderPayoff E p σs α = expect (recvMarg E p σs) (recvValue E α) := by
  unfold recvMarg
  rw [expect_bind _ _ (bdd_recvValue E α), expect_fintype]
  unfold senderPayoff Environment.π0
  congr 1; ext θ; congr 1
  rw [expect_bind _ _ (bdd_recvValue E α)]
  rfl

theorem recvMarg_apply (p : PMF ℕ) (σs : SenderStrategy Θ) (h : Hist Θ) :
    recvMarg E p σs h = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  unfold recvMarg
  rw [PMF.bind_apply, tsum_fintype]
  rfl

variable {E} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem recvInfo_nonempty_of_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {h : Hist Θ}
    (hh : recvMarg E p σs h ≠ 0) : (recvInfo p h).Nonempty := by
  rw [recvMarg_apply] at hh
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [← nu_recv_theta hν hind h θ] at hθ
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  rw [hc, Set.empty_inter, hν.empty _ subset_rfl (feasible_nonempty E p)] at hθ
  exact hθ rfl

theorem recvBelief_simplex (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
  unfold recvBelief
  rw [← ENNReal.toReal_sum (fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (cps_le_one hν hRs hR _))]
  simp only [← cpsM_apply hν hRs hR]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.symm.trans h2)) (fun _ _ => mset _)]
  have : (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) = Set.univ := by
    ext P; simp
  rw [this, cpsM_apply, hν.univ _ hRs hR, ENNReal.toReal_one]

theorem prior_simplex (E : Environment Θ A) : E.π0 ∈ stdSimplex ℝ Θ :=
  ⟨fun θ => ENNReal.toReal_nonneg, by unfold Environment.π0; exact pmf_fintype_sum_toReal _⟩

/-- the receiver's posterior as a point of the simplex (the prior off the reachable sets) -/
noncomputable def post (E : Environment Θ A) (hν : IsCPS p ν) (h : Hist Θ) : Belief Θ := by
  classical
  exact if hR : (recvInfo p h).Nonempty then ⟨recvBelief ν p h, recvBelief_simplex hν hR⟩
    else ⟨E.π0, prior_simplex E⟩

theorem post_eq (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    (post E hν h : Θ → ℝ) = recvBelief ν p h := by
  unfold post; rw [dif_pos hR]; rfl

/-- Bayes rule in real numbers: `μ(θ | h) · P(h) = P(θ, h)`. -/
theorem post_mul_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    (post E hν h : Θ → ℝ) θ * (recvMarg E p σs h).toReal =
      (E.prior θ * ∑' t, p t * σs.recvLaw θ t h).toReal := by
  by_cases hm : recvMarg E p σs h = 0
  · rw [hm, ENNReal.toReal_zero, mul_zero]
    rw [recvMarg_apply, Finset.sum_eq_zero_iff] at hm
    rw [hm θ (Finset.mem_univ _), ENNReal.toReal_zero]
  · have hR := recvInfo_nonempty_of_marg hν hind hm
    rw [post_eq hν hR]
    unfold recvBelief
    rw [← ENNReal.toReal_mul, recvMarg_apply, ← nu_recv hν hind h, recv_bayes hν hind h hR θ]

theorem bayesPlausible_post (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) :
    expect (recvMarg E p σs) (fun h => (post E hν h : Θ → ℝ) θ) = E.π0 θ := by
  unfold expect
  simp only [mul_comm ((recvMarg E p σs _).toReal), post_mul_marg hν hind]
  rw [← ENNReal.tsum_toReal_eq]
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rfl
  · intro h
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∑' t, p t * σs.recvLaw θ t h ≤ ∑' t, p t * 1 :=
          ENNReal.tsum_le_tsum fun t => by gcongr; exact PMF.coe_le_one _ _
      _ = 1 := by simp

end Infra

end SelectiveDisclosure


/-! Compactness and semicontinuity facts on the space of distributions of beliefs (Lemma 4). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace SelectiveDisclosure

namespace Infra

section General

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]

/-- `σ ↦ σ(F)` is upper semicontinuous for closed `F` (portmanteau). -/
theorem usc_measure_closed {F : Set X} (hF : IsClosed F) :
    UpperSemicontinuous fun σ : ProbabilityMeasure X => ((σ : Measure X) F).toReal := by
  intro σ y hy
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (L := 𝓝 σ) (μs := id) tendsto_id hF
  have hy0 : 0 < y := lt_of_le_of_lt ENNReal.toReal_nonneg hy
  have h1 : (σ : Measure X) F < ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ F)]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
  have := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim h1)
  filter_upwards [this] with σ' h
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- `σ ↦ σ(G)` is lower semicontinuous for open `G` (portmanteau). -/
theorem lsc_measure_open {G : Set X} (hG : IsOpen G) :
    LowerSemicontinuous fun σ : ProbabilityMeasure X => (σ : Measure X) G := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro σ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 σ) (μs := id) tendsto_id hG

theorem integral_const_prob (σ : ProbabilityMeasure X) (c : ℝ) :
    ∫ _x, c ∂(σ : Measure X) = c := by
  simp

/-- The integral of a function with finitely many values and closed superlevel sets is upper
semicontinuous in the measure. -/
theorem usc_integral_finite :
    ∀ (n : ℕ) (f : X → ℝ) (V : Finset ℝ), V.card ≤ n → (∀ x, f x ∈ V) →
      (∀ c, IsClosed {x | c ≤ f x}) →
      UpperSemicontinuous fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X) := by
  intro n
  induction n with
  | zero =>
    intro f V hV hf _
    have : V = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hV)
    have hc : ∀ x, f x = 0 := fun x => by have := hf x; simp_all
    have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => 0 := by
      funext σ; simp [hc]
    rw [this]; exact upperSemicontinuous_const
  | succ n ih =>
    intro f V hV hf hcl
    by_cases h1 : V.card ≤ 1
    · -- constant function
      have hconst : ∃ c, ∀ x, f x = c := by
        rcases Finset.card_le_one.1 h1 with hle
        by_cases hX : Nonempty X
        · obtain ⟨x0⟩ := hX
          exact ⟨f x0, fun x => hle _ (hf x) _ (hf x0)⟩
        · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩
      obtain ⟨c, hc⟩ := hconst
      have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => c := by
        funext σ; simp [hc]
      rw [this]; exact upperSemicontinuous_const
    · push_neg at h1
      have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
      set M := V.max' hVne with hM
      set V' := V.erase M with hV'
      have hV'card : V'.card = V.card - 1 := Finset.card_erase_of_mem (V.max'_mem hVne)
      have hV'ne : V'.Nonempty := Finset.card_pos.1 (by omega)
      set M' := V'.max' hV'ne with hM'
      have hM'V : M' ∈ V := Finset.mem_of_mem_erase (V'.max'_mem hV'ne)
      have hM'ne : M' ≠ M := Finset.ne_of_mem_erase (V'.max'_mem hV'ne)
      have hM'le : M' ≤ M := V.le_max' _ hM'V
      have hM'lt : M' < M := lt_of_le_of_ne hM'le hM'ne
      set g : X → ℝ := fun x => min (f x) M' with hg
      set F : Set X := {x | M ≤ f x} with hF
      have hgV : ∀ x, g x ∈ V' := by
        intro x
        by_cases hx : f x = M
        · simp only [hg, hx, min_eq_right hM'le]; exact V'.max'_mem hV'ne
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨hx, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp only [hg, min_eq_left this]; exact hxV'
      have hgcl : ∀ c, IsClosed {x | c ≤ g x} := by
        intro c
        have : {x | c ≤ g x} = {x | c ≤ f x} ∩ {_x | c ≤ M'} := by
          ext x; simp [hg, le_min_iff]
        rw [this]
        exact (hcl c).inter (by by_cases hc : c ≤ M' <;> simp [hc])
      have ihg := ih g V' (by omega) hgV hgcl
      have hFcl : IsClosed F := hcl M
      have hdecomp : ∀ x, f x = g x + (M - M') * F.indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : M ≤ f x
        · have hfx : f x = M := le_antisymm (V.le_max' _ (hf x)) hx
          simp [hg, hF, Set.indicator, hx, hfx, min_eq_right hM'le]
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨fun h => hx h.ge, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp [hg, hF, Set.indicator, hx, min_eq_left this]
      -- measurability and boundedness
      have hmeas : ∀ (h : X → ℝ), (∀ c, IsClosed {x | c ≤ h x}) → Measurable h := fun h hh =>
        measurable_of_Ici fun c => (hh c).measurableSet
      have hbdd : ∀ (h : X → ℝ) (W : Finset ℝ), (∀ x, h x ∈ W) → ∀ x, ‖h x‖ ≤ ∑ w ∈ W, |w| :=
        fun h W hW x => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun w => |w|) (fun w _ => abs_nonneg w) (hW x)
      have hint : ∀ σ : ProbabilityMeasure X, Integrable g (σ : Measure X) := fun σ =>
        Integrable.of_bound (hmeas g hgcl).aestronglyMeasurable (∑ w ∈ V', |w|)
          (Eventually.of_forall (hbdd g V' hgV))
      have hintF : ∀ σ : ProbabilityMeasure X,
          Integrable (fun x => (M - M') * F.indicator (fun _ => (1 : ℝ)) x) (σ : Measure X) :=
        fun σ => ((integrable_const (1 : ℝ)).indicator hFcl.measurableSet).const_mul _
      have heq : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) =
          fun σ : ProbabilityMeasure X => (∫ x, g x ∂(σ : Measure X)) + (fun t => (M - M') * t)
            (((σ : Measure X) F).toReal) := by
        funext σ
        simp_rw [hdecomp]
        rw [integral_add (hint σ) (hintF σ), integral_const_mul,
          integral_indicator_const _ hFcl.measurableSet]
        simp [Measure.real]
      rw [heq]
      refine ihg.add ?_
      exact Continuous.comp_upperSemicontinuous (g := fun t : ℝ => (M - M') * t)
        (continuous_const.mul continuous_id) (usc_measure_closed hFcl)
        (fun a b hab => mul_le_mul_of_nonneg_left hab (by linarith))

end General

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

instance compactBelief : CompactSpace (Belief Θ) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Θ)

theorem continuous_coord (θ : Θ) : Continuous fun π : Belief Θ => (π : Θ → ℝ) θ :=
  (continuous_apply θ).comp continuous_subtype_val

theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} =
      ⋂ a', {π : Belief Θ | E.recvPayoff (π : Θ → ℝ) a' ≤ E.recvPayoff (π : Θ → ℝ) a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  refine isClosed_iInter fun a' => isClosed_le ?_ ?_ <;>
  · unfold Environment.recvPayoff
    exact continuous_finsetSum _ fun θ _ => (continuous_coord θ).mul continuous_const

theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a, a ∈ E.Astar π ∧ c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := uBar_mem E π
    exact ⟨a, ha, he ▸ h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (us_le_uBar E ha)

theorem isClosed_uBar_ge [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a),
        {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

/-- `σ ↦ E_σ ū` is upper semicontinuous. -/
theorem usc_expUBar [Nonempty A] (E : Environment Θ A) :
    UpperSemicontinuous fun σ : ProbabilityMeasure (Belief Θ) => E.expUBar σ := by
  unfold Environment.expUBar
  refine usc_integral_finite _ (fun π : Belief Θ => E.uBar (π : Θ → ℝ))
    (Finset.univ.image E.us) le_rfl (fun π => ?_) (isClosed_uBar_ge E)
  obtain ⟨a, _, ha⟩ := uBar_mem E (π : Θ → ℝ)
  rw [← ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

theorem coord_abs_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the coordinate as a bounded continuous function -/
noncomputable def coordBCF (θ : Θ) : Belief Θ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun π : Belief Θ => (π : Θ → ℝ) θ, continuous_coord θ⟩ : C(Belief Θ, ℝ)) 2
    (fun (π π' : Belief Θ) => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := coord_abs_le π θ
      have h2 := coord_abs_le π' θ
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])

end Infra

end SelectiveDisclosure


/-! Proposition 1, part 1: every PEBE payoff lies in `[V̲(π₀), V̄(π₀)]`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem expUBar_le_bound [Nonempty A] (E : Environment Θ A)
    (σ : ProbabilityMeasure (Belief Θ)) : E.expUBar σ ≤ usBound E := by
  unfold Environment.expUBar
  have := norm_integral_le_of_norm_le_const (μ := (σ : Measure (Belief Θ)))
    (f := fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (C := usBound E)
    (Filter.Eventually.of_forall fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem le_Vbar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))
    (hσ : E.BayesPlausible σ) : E.expUBar σ ≤ E.Vbar :=
  le_csSup ⟨usBound E, by rintro v ⟨σ', -, rfl⟩; exact expUBar_le_bound E σ'⟩ ⟨σ, hσ, rfl⟩

theorem belief_coord_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the probability measure of a law of beliefs -/
noncomputable def ofPMF (q : PMF (Belief Θ)) : ProbabilityMeasure (Belief Θ) :=
  ⟨q.toMeasure, inferInstance⟩

theorem expUBar_ofPMF [Nonempty A] (E : Environment Θ A) (q : PMF (Belief Θ)) :
    E.expUBar (ofPMF q) = expect q (fun π => E.uBar (π : Θ → ℝ)) :=
  integral_pmf q ⟨_, fun π => abs_uBar_le E _⟩

theorem bayesPlausible_ofPMF (E : Environment Θ A) (q : PMF (Belief Θ))
    (hq : ∀ θ, expect q (fun π => (π : Θ → ℝ) θ) = E.π0 θ) : E.BayesPlausible (ofPMF q) := by
  intro θ
  have hb : Bdd fun π : Belief Θ => (π : Θ → ℝ) θ := ⟨1, fun π => belief_coord_le π θ⟩
  have := integral_pmf q hb
  unfold ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [this, hq]

theorem payoff_le_Vbar [Nonempty A] {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)} (hpebe : IsPEBE E p σs α ν) :
    senderPayoff E p σs α ≤ E.Vbar := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hrecv := hpebe.2.2.1
  set M := recvMarg E p σs
  set q : PMF (Belief Θ) := M.map (post E hν)
  have hbu : Bdd fun π : Belief Θ => E.uBar (π : Θ → ℝ) := ⟨_, fun π => abs_uBar_le E _⟩
  calc senderPayoff E p σs α = expect M (recvValue E α) := senderPayoff_eq E p σs α
    _ ≤ expect M (fun h => E.uBar (post E hν h : Θ → ℝ)) := by
        refine expect_mono M (bdd_recvValue E α) ⟨_, fun h => abs_uBar_le E _⟩ fun h hh => ?_
        have hR := recvInfo_nonempty_of_marg hν hind hh
        rw [post_eq hν hR]
        exact recvValue_le_uBar E α h _ (hrecv h hR)
    _ = expect q (fun π => E.uBar (π : Θ → ℝ)) := (expect_map M _ hbu).symm
    _ = E.expUBar (ofPMF q) := (expUBar_ofPMF E q).symm
    _ ≤ E.Vbar := by
        refine le_Vbar E _ (bayesPlausible_ofPMF E q fun θ => ?_)
        rw [expect_map M _ ⟨1, fun π => belief_coord_le π θ⟩]
        exact bayesPlausible_post hν hind θ

/-! ### The full-revelation deviation -/

/-- index of a state -/
noncomputable def idx (θ : Θ) : ℕ := (Fintype.equivFin Θ θ : ℕ)

theorem idx_inj {θ θ' : Θ} (h : idx θ = idx θ') : θ = θ' :=
  (Fintype.equivFin Θ).injective (Fin.ext h)

/-- A fully revealing experiment. -/
noncomputable def expFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : Experiment Θ :=
  fun θ => PMF.pure (idx θ)

/-- Reveal the state initially, then do nothing and disclose nothing. -/
noncomputable def stratFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : SenderStrategy Θ where
  init := PMF.pure (expFR Θ)
  next := fun _ _ => PMF.pure none
  disclose := fun _ _ => PMF.pure ∅

theorem addRun_stop (σs : SenderStrategy Θ) (hσ : ∀ t h, σs.next t h = PMF.pure none)
    (θ : Θ) (t : ℕ) : ∀ m h, σs.addRun θ t m h = PMF.pure h := by
  intro m
  induction m with
  | zero => intro h; rfl
  | succ m ih => intro h; simp [SenderStrategy.addRun, hσ]

theorem recvLaw_stratFR (θ : Θ) (t : ℕ) :
    (stratFR Θ).recvLaw θ t = PMF.pure [(expFR Θ, idx θ)] := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc
  simp only [addRun_stop (stratFR Θ) (fun _ _ => rfl)]
  simp [stratFR, expFR, disclosed, PMF.pure_map]

/-- Astar at a degenerate belief is a singleton under Assumption 1. -/
theorem astar_single [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1) (θ : Θ) :
    ∃ a, E.Astar (Pi.single θ 1) = {a} := by
  obtain ⟨a, ha⟩ := astar_nonempty E (Pi.single θ 1)
  have hδ : (Pi.single θ 1 : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
    refine ⟨fun θ' => ?_, ?_⟩
    · by_cases h : θ' = θ
      · subst h; simp
      · simp [Pi.single_apply, h]
    · simp
  obtain ⟨π', hπ', hsupp, hA⟩ := hA1 a _ hδ ha
  have : π' = Pi.single θ 1 := by
    have h0 : ∀ θ', θ' ≠ θ → π' θ' = 0 := by
      intro θ' hθ'
      by_contra hc
      have := hsupp θ' hc
      simp [Pi.single_apply, hθ'] at this
    have hs := hπ'.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)] at hs
    rw [Finset.sum_eq_zero (fun θ' h' => h0 θ' (Finset.ne_of_mem_erase h'))] at hs
    ext θ'
    by_cases h : θ' = θ
    · subst h; simp; linarith
    · simp [Pi.single_apply, h, h0 θ' h]
  exact ⟨a, this ▸ hA⟩

theorem uLow_eq_uBar_of_single [Nonempty A] (E : Environment Θ A) {π : Θ → ℝ} {a : A}
    (h : E.Astar π = {a}) : E.uLow π = E.us a ∧ E.uBar π = E.us a := by
  unfold Environment.uLow Environment.uBar
  rw [h, Set.image_singleton, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

theorem payoff_ge_VLow [Nonempty A] {E : Environment Θ A} (hA1 : E.Assumption1) {p : PMF ℕ}
    {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)}
    (hpebe : IsPEBE E p σs α ν) : E.VLow ≤ senderPayoff E p σs α := by
  have hν := hpebe.1
  have hrecv := hpebe.2.2.1
  refine le_trans (le_of_eq ?_) (hpebe.2.2.2.1 (stratFR Θ))
  obtain ⟨t0, ht0⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  -- the receiver's value at a revealing history
  have hval : ∀ θ, recvValue E α [(expFR Θ, idx θ)] = E.uState θ := by
    intro θ
    set h : Hist Θ := [(expFR Θ, idx θ)]
    have hR : (recvInfo p h).Nonempty :=
      ⟨⟨θ, t0, h, ∅⟩, ⟨ht0, by simp [h], by simp [h], by simp [h, expFR], by simp⟩,
        by simp [h, disclosed]⟩
    have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
    have hsub : recvInfo p h ⊆ {P : Play Θ | P.θ = θ} := by
      rintro P ⟨hF, hd⟩
      have hx : (expFR Θ, idx θ) ∈ P.hs := mem_of_mem_disclosed (by rw [hd]; exact List.mem_singleton_self _)
      have := hF.2.2.2.1 _ hx
      simp only [expFR, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at this
      exact idx_inj this.symm
    have hbel : recvBelief ν p h = Pi.single θ 1 := by
      ext θ'
      unfold recvBelief
      by_cases hθ : θ' = θ
      · subst hθ; rw [cps_eq_one hν hRs hR hsub]; simp
      · have : ν (recvInfo p h) {P | P.θ = θ'} = 0 := by
          rw [cps_inter hν hRs hR]
          have : {P : Play Θ | P.θ = θ'} ∩ recvInfo p h = ∅ := by
            ext P; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h1 h2; exact hθ (h1.symm.trans (hsub h2))
          rw [this, hν.empty _ hRs hR]
        rw [this]; simp [Pi.single_apply, hθ]
    obtain ⟨a, ha⟩ := astar_single E hA1 θ
    obtain ⟨h1, h2⟩ := uLow_eq_uBar_of_single E ha
    have hα := hrecv h hR
    rw [hbel] at hα
    have le1 := recvValue_le_uBar E α h _ hα
    have le2 := uLow_le_recvValue E α h _ hα
    unfold Environment.uState
    rw [h2] at le1 ⊢; rw [h1] at le2
    linarith
  unfold senderPayoff Environment.VLow
  refine Finset.sum_congr rfl fun θ _ => ?_
  congr 1
  simp only [recvLaw_stratFR, expect_pure, hval]
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

end Infra

end SelectiveDisclosure


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem isClosed_bayesPlausible (E : Environment Θ A) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} := by
  have : {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} =
      ⋂ θ, (fun σ : ProbabilityMeasure (Belief Θ) =>
        ∫ π, coordBCF θ π ∂(σ : Measure (Belief Θ))) ⁻¹' {E.π0 θ} := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Environment.BayesPlausible]
    rfl
  rw [this]
  exact isClosed_iInter fun θ =>
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _))

theorem isClosed_measure_le {G : Set (Belief Θ)} (hG : IsOpen G) (c : ENNReal) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | (σ : Measure (Belief Θ)) G ≤ c} :=
  (lsc_measure_open hG).isClosed_preimage c

/-- Lemma 4, abstract form. -/
theorem lemma4_core [Nonempty A] (E : Environment Θ A) (σstar : ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) (πl : Belief Θ) (hπl : Induces σstar πl) (θ : Θ) (r : ℝ)
    (hr : 0 < r) (hball : ∀ π : Belief Θ, dist π πl < r → (πl : Θ → ℝ) θ / 2 < (π : Θ → ℝ) θ) :
    ∃ η > 0, ∃ ε > 0, ∀ σ : ProbabilityMeasure (Belief Θ), E.BayesPlausible σ →
      E.Vbar - η < E.expUBar σ → ε ≤ E.condOnState σ θ (Metric.ball πl r) := by
  set B := Metric.ball πl r with hB
  set m := ((σstar : Measure (Belief Θ)) B).toReal with hm
  have hm0 : 0 < m := by
    have h1 : (σstar : Measure (Belief Θ)) {πl} ≤ (σstar : Measure (Belief Θ)) B :=
      measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hr))
    have h2 : (σstar : Measure (Belief Θ)) B ≠ 0 := fun h => hπl (le_antisymm (h ▸ h1) bot_le)
    exact ENNReal.toReal_pos h2 (measure_ne_top _ _)
  set C := {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ ∧
    (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2)} with hC
  have hCc : IsCompact C :=
    ((isClosed_bayesPlausible E).inter (isClosed_measure_le Metric.isOpen_ball _)).isCompact
  -- the key gap: some η > 0 with η ≤ m/2 such that BP σ with large value lies outside C
  obtain ⟨η, hη0, hηm, hηC⟩ : ∃ η > 0, η ≤ m / 2 ∧ ∀ σ ∈ C, E.expUBar σ ≤ E.Vbar - η := by
    by_cases hne : C.Nonempty
    · obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc ((usc_expUBar E).upperSemicontinuousOn C)
      have hle : E.expUBar σc ≤ E.Vbar := le_Vbar E σc hσc.1
      have hlt : E.expUBar σc < E.Vbar := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hopt : E.IsOptimal σc := ⟨hσc.1, heq⟩
        have := hA2.2 σc hopt
        subst this
        have h2 := hσc.2
        have : m ≤ m / 2 := by
          rw [hm]
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h2
            |>.trans (ENNReal.toReal_ofReal (by linarith)).le
        linarith
      refine ⟨min (E.Vbar - E.expUBar σc) (m / 2), lt_min (by linarith) (by linarith),
        min_le_right _ _, fun σ hσ => ?_⟩
      have := hmax hσ
      simp only [Set.mem_setOf_eq] at this
      linarith [min_le_left (E.Vbar - E.expUBar σc) (m / 2)]
    · refine ⟨m / 2, by linarith, le_rfl, fun σ hσ => (hne ⟨σ, hσ⟩).elim⟩
  have hπlθ : 0 < (πl : Θ → ℝ) θ := by
    have := hball πl (by rw [dist_self]; exact hr)
    linarith
  have hπ0 : 0 < E.π0 θ := ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)
  refine ⟨η, hη0, (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η, by positivity, fun σ hσ hval => ?_⟩
  have hout : σ ∉ C := fun hσC => by linarith [hηC σ hσC]
  have hgt : m / 2 < ((σ : Measure (Belief Θ)) B).toReal := by
    have : ¬ (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2) := fun h => hout ⟨hσ, h⟩
    push_neg at this
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 this
  unfold Environment.condOnState
  have hint : IntegrableOn (fun π : Belief Θ => (π : Θ → ℝ) θ / E.π0 θ) B
      (σ : Measure (Belief Θ)) := by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound ((continuous_coord θ).div_const _).aestronglyMeasurable
      (1 / E.π0 θ) (Eventually.of_forall fun π => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hπ0]
    exact div_le_div_of_nonneg_right (coord_abs_le π θ) hπ0.le
  calc (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η
      ≤ (πl : Θ → ℝ) θ / (2 * E.π0 θ) * ((σ : Measure (Belief Θ)) B).toReal := by
        gcongr; linarith
    _ = ∫ _π in B, (πl : Θ → ℝ) θ / 2 / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
    _ ≤ ∫ π in B, (π : Θ → ℝ) θ / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint
          Metric.isOpen_ball.measurableSet fun π hπ => ?_
        exact div_le_div_of_nonneg_right (hball π hπ).le hπ0.le

end Infra

end SelectiveDisclosure



/-! Existence of an optimal experiment (the value `V̄(π₀)` is attained). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the prior as a point of the simplex -/
noncomputable def priorB (E : Environment Θ A) : Belief Θ := ⟨E.π0, prior_simplex E⟩

/-- the uninformative experiment: all mass on the prior -/
noncomputable def noInfo (E : Environment Θ A) : ProbabilityMeasure (Belief Θ) :=
  ⟨Measure.dirac (priorB E), inferInstance⟩

theorem noInfo_bp (E : Environment Θ A) : E.BayesPlausible (noInfo E) := by
  intro θ
  show ∫ π, (π : Θ → ℝ) θ ∂(Measure.dirac (priorB E)) = E.π0 θ
  rw [integral_dirac]
  rfl

/-- **Existence of an optimal experiment.** For every environment (finite states and actions),
some Bayes-plausible distribution of posteriors attains the commitment value `V̄(π₀)`. -/
theorem exists_optimal [Nonempty A] (E : Environment Θ A) :
    ∃ σ : ProbabilityMeasure (Belief Θ), E.IsOptimal σ := by
  set C := {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ}
  have hCc : IsCompact C := (isClosed_bayesPlausible E).isCompact
  have hne : C.Nonempty := ⟨noInfo E, noInfo_bp E⟩
  obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc
    ((usc_expUBar E).upperSemicontinuousOn C)
  refine ⟨σc, hσc, le_antisymm (le_Vbar E σc hσc) (csSup_le ⟨_, σc, hσc, rfl⟩ ?_)⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact hmax hσ

end Infra

end SelectiveDisclosure


/-! Concavity of the commitment value in the prior (splitting). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem uBar_congr {E E' : Environment Θ A} (hus : E'.us = E.us) (hur : E'.ur = E.ur)
    (π : Θ → ℝ) : E'.uBar π = E.uBar π := by
  simp only [Environment.uBar, Environment.Astar, Environment.recvPayoff, hus, hur]

theorem integrable_coord' (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) :
    Integrable (fun π : Belief Θ => (π : Θ → ℝ) θ) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem integrable_uBar' [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) :
    Integrable (fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet).aestronglyMeasurable
    (usBound E) (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)

/-- the mixture `Σ wᵢ σᵢ` of distributions of beliefs -/
noncomputable def mixM {ι : Type*} [Fintype ι] (w : ι → ℝ) (σ : ι → ProbabilityMeasure (Belief Θ)) :
    Measure (Belief Θ) :=
  ∑ i, ENNReal.ofReal (w i) • (σ i : Measure (Belief Θ))

theorem mixM_univ {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : ι → ProbabilityMeasure (Belief Θ)) : mixM w σ Set.univ = 1 := by
  unfold mixM
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]

theorem integral_mixM {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (σ : ι → ProbabilityMeasure (Belief Θ)) (f : Belief Θ → ℝ)
    (hf : ∀ i, Integrable f (σ i : Measure (Belief Θ))) :
    ∫ π, f π ∂(mixM w σ) = ∑ i, w i * ∫ π, f π ∂(σ i : Measure (Belief Θ)) := by
  unfold mixM
  rw [integral_finsetSum_measure fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i), smul_eq_mul]

/-- **Concavity of `V̄` in the prior.** If the prior `π₀` of `E` is a convex combination
`Σ wᵢ πᵢ` of the priors of environments `Eᵢ` with the same payoffs, then
`Σ wᵢ V̄(πᵢ) ≤ V̄(π₀)`. -/
theorem Vbar_concave [Nonempty A] {ι : Type*} [Fintype ι] (E : Environment Θ A)
    (Ei : ι → Environment Θ A) (hus : ∀ i, (Ei i).us = E.us) (hur : ∀ i, (Ei i).ur = E.ur)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hmix : ∀ θ, ∑ i, w i * (Ei i).π0 θ = E.π0 θ) :
    ∑ i, w i * (Ei i).Vbar ≤ E.Vbar := by
  choose σ hσ using fun i => exists_optimal (Ei i)
  have : IsProbabilityMeasure (mixM w σ) := ⟨mixM_univ w hw0 hw1 σ⟩
  set σm : ProbabilityMeasure (Belief Θ) := ⟨mixM w σ, inferInstance⟩
  have hbp : E.BayesPlausible σm := by
    intro θ
    show ∫ π, (π : Θ → ℝ) θ ∂(mixM w σ) = E.π0 θ
    rw [integral_mixM w hw0 σ _ fun i => integrable_coord' (σ i) θ, ← hmix θ]
    exact Finset.sum_congr rfl fun i _ => by rw [(hσ i).1 θ]
  have hval : E.expUBar σm = ∑ i, w i * (Ei i).Vbar := by
    show ∫ π, E.uBar (π : Θ → ℝ) ∂(mixM w σ) = _
    rw [integral_mixM w hw0 σ _ fun i => integrable_uBar' E (σ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hσ i).2]
    unfold Environment.expUBar
    congr 1
    refine integral_congr_ae (ae_of_all _ fun π => ?_)
    exact (uBar_congr (hus i) (hur i) _).symm
  rw [← hval]
  exact le_Vbar E σm hbp

end Infra

end SelectiveDisclosure


/-! The commitment value `cavU` at an arbitrary belief: attainment, `ū ≤ cavU`, and Jensen's
inequality for one experiment (Bayesian updating). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem isClosed_split (μ : Θ → ℝ) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ} := by
  have : {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ} =
      ⋂ θ, (fun σ : ProbabilityMeasure (Belief Θ) =>
        ∫ π, coordBCF θ π ∂(σ : Measure (Belief Θ))) ⁻¹' {μ θ} := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, IsSplitOf]
    rfl
  rw [this]
  exact isClosed_iInter fun θ =>
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _))

/-- the point mass at a belief -/
noncomputable def diracB (b : Belief Θ) : ProbabilityMeasure (Belief Θ) :=
  ⟨Measure.dirac b, inferInstance⟩

theorem diracB_split (b : Belief Θ) : IsSplitOf (b : Θ → ℝ) (diracB b) := by
  intro θ
  show ∫ π, (π : Θ → ℝ) θ ∂(Measure.dirac b) = _
  rw [integral_dirac]

theorem expUBar_diracB [Nonempty A] (E : Environment Θ A) (b : Belief Θ) :
    E.expUBar (diracB b) = E.uBar (b : Θ → ℝ) := by
  show ∫ π, E.uBar (π : Θ → ℝ) ∂(Measure.dirac b) = _
  rw [integral_dirac]

theorem cavU_bdd [Nonempty A] (E : Environment Θ A) (μ : Θ → ℝ) :
    BddAbove {v | ∃ σ : ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = v} :=
  ⟨usBound E, by rintro v ⟨σ', -, rfl⟩; exact expUBar_le_bound E σ'⟩

theorem le_cavU [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} {σ : ProbabilityMeasure (Belief Θ)}
    (hσ : IsSplitOf μ σ) : E.expUBar σ ≤ E.cavU μ :=
  le_csSup (cavU_bdd E μ) ⟨σ, hσ, rfl⟩

theorem uBar_le_cavU [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    E.uBar μ ≤ E.cavU μ := by
  have := le_cavU E (diracB_split ⟨μ, hμ⟩)
  rwa [expUBar_diracB] at this

/-- the commitment value at a belief is attained -/
theorem cavU_attained [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ σ : ProbabilityMeasure (Belief Θ), IsSplitOf μ σ ∧ E.expUBar σ = E.cavU μ := by
  set C := {σ : ProbabilityMeasure (Belief Θ) | IsSplitOf μ σ}
  have hCc : IsCompact C := (isClosed_split μ).isCompact
  have hne : C.Nonempty := ⟨diracB ⟨μ, hμ⟩, diracB_split ⟨μ, hμ⟩⟩
  obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc
    ((usc_expUBar E).upperSemicontinuousOn C)
  refine ⟨σc, hσc, le_antisymm (le_cavU E hσc) (csSup_le ⟨_, σc, hσc, rfl⟩ ?_)⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact hmax hσ

theorem cavU_prior (E : Environment Θ A) : E.cavU E.π0 = E.Vbar := rfl

/-! ### Jensen's inequality for one experiment -/

/-- the probability of outcome `s` under the belief `μ` -/
noncomputable def probOut (μ : Θ → ℝ) (e : Experiment Θ) (s : ℕ) : ℝ :=
  ∑ θ, μ θ * (e θ s).toReal

theorem probOut_nonneg {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ) :
    0 ≤ probOut μ e s :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg

theorem summable_term (μ : Θ → ℝ) (e : Experiment Θ) (θ : Θ) :
    Summable fun s => μ θ * (e θ s).toReal :=
  (pmf_summable_toReal (e θ)).mul_left _

theorem summable_probOut (μ : Θ → ℝ) (e : Experiment Θ) : Summable (probOut μ e) :=
  summable_sum fun θ _ => summable_term μ e θ

theorem tsum_term (μ : Θ → ℝ) (e : Experiment Θ) (θ : Θ) :
    ∑' s, μ θ * (e θ s).toReal = μ θ := by
  rw [(pmf_summable_toReal (e θ)).tsum_mul_left, pmf_tsum_toReal, mul_one]

theorem tsum_probOut {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, probOut μ e s = 1 := by
  unfold probOut
  rw [Summable.tsum_finsetSum fun θ _ => summable_term μ e θ]
  simp_rw [tsum_term]
  exact hμ.2

theorem term_eq_zero {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {e : Experiment Θ} {s : ℕ}
    (h : probOut μ e s = 0) (θ : Θ) : μ θ * (e θ s).toReal = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg)).1 h θ
    (Finset.mem_univ θ)

theorem postOf_simplex {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {e : Experiment Θ} {s : ℕ}
    (h : probOut μ e s ≠ 0) : postOf μ e s ∈ stdSimplex ℝ Θ := by
  have hpos : 0 < probOut μ e s := lt_of_le_of_ne (probOut_nonneg hμ e s) (Ne.symm h)
  refine ⟨fun θ => div_nonneg (mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg) hpos.le, ?_⟩
  unfold postOf
  rw [← Finset.sum_div]
  exact div_self h

theorem probOut_mul_postOf {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ)
    (θ : Θ) : probOut μ e s * postOf μ e s θ = μ θ * (e θ s).toReal := by
  by_cases h : probOut μ e s = 0
  · rw [h, zero_mul, term_eq_zero hμ h θ]
  · unfold postOf; change probOut μ e s * (μ θ * (e θ s).toReal / probOut μ e s) = _
    field_simp

theorem integrable_bdd {ν : Measure (Belief Θ)} [IsFiniteMeasure ν] {f : Belief Θ → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ π, |f π| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun π => by
    rw [Real.norm_eq_abs]; exact hC π)

/-- **Jensen's inequality for an experiment.** Running an experiment `e` at the belief `μ` and then
continuing optimally at every posterior cannot beat the commitment value at `μ`:
`Σ_s P(s) cavU(μ_s) ≤ cavU(μ)`. -/
theorem cavU_jensen [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * E.cavU (postOf μ e s) ≤ E.cavU μ := by
  classical
  -- optimal splits of the posteriors
  have hopt : ∀ s, ∃ σ : ProbabilityMeasure (Belief Θ),
      probOut μ e s ≠ 0 → IsSplitOf (postOf μ e s) σ ∧ E.expUBar σ = E.cavU (postOf μ e s) := by
    intro s
    by_cases h : probOut μ e s = 0
    · exact ⟨diracB ⟨μ, hμ⟩, fun h' => absurd h h'⟩
    · obtain ⟨σ, h1, h2⟩ := cavU_attained E (postOf_simplex hμ h)
      exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
  choose σ hσ using hopt
  set P := probOut μ e
  have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hμ e
  set M : Measure (Belief Θ) := Measure.sum fun s => ENNReal.ofReal (P s) • (σ s : Measure (Belief Θ))
  have hMuniv : M Set.univ = 1 := by
    simp only [M, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hP0 (summable_probOut μ e), tsum_probOut hμ e,
      ENNReal.ofReal_one]
  have hMprob : IsProbabilityMeasure M := ⟨hMuniv⟩
  -- integrals against the mixture
  have hint : ∀ f : Belief Θ → ℝ, Measurable f → ∀ C, (∀ π, |f π| ≤ C) →
      ∫ π, f π ∂M = ∑' s, P s * ∫ π, f π ∂(σ s : Measure (Belief Θ)) := by
    intro f hf C hC
    rw [integral_sum_measure (integrable_bdd hf C hC)]
    refine tsum_congr fun s => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hP0 s), smul_eq_mul]
  set σm : ProbabilityMeasure (Belief Θ) := ⟨M, hMprob⟩
  have hsplit : IsSplitOf μ σm := by
    intro θ
    show ∫ π, (π : Θ → ℝ) θ ∂M = μ θ
    rw [hint _ (continuous_coord θ).measurable 1 fun π => coord_abs_le π θ]
    have : ∀ s, P s * ∫ π, (π : Θ → ℝ) θ ∂(σ s : Measure (Belief Θ)) = μ θ * (e θ s).toReal := by
      intro s
      by_cases h : P s = 0
      · rw [h, zero_mul, term_eq_zero hμ h θ]
      · rw [(hσ s h).1 θ]; exact probOut_mul_postOf hμ e s θ
    simp_rw [this]
    exact tsum_term μ e θ
  have hval : E.expUBar σm = ∑' s, P s * E.cavU (postOf μ e s) := by
    show ∫ π, E.uBar (π : Θ → ℝ) ∂M = _
    rw [hint _ (measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet) (usBound E)
      fun π => abs_uBar_le E _]
    refine tsum_congr fun s => ?_
    by_cases h : P s = 0
    · rw [h, zero_mul, zero_mul]
    · rw [← (hσ s h).2]; rfl
  rw [← hval]
  exact le_cavU E hsplit

end Infra

end SelectiveDisclosure


/-! Jensen's inequality along the sender's adaptive experimentation. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- iterated Bayesian updating along a list of experiment-outcome pairs -/
noncomputable def postList (b : Θ → ℝ) (ext : Hist Θ) : Θ → ℝ :=
  ext.foldl (fun μ x => postOf μ x.1 x.2) b

theorem postList_nil (b : Θ → ℝ) : postList b [] = b := rfl

theorem postList_cons (b : Θ → ℝ) (x : Experiment Θ × ℕ) (ext : Hist Θ) :
    postList b (x :: ext) = postList (postOf b x.1 x.2) ext := rfl

theorem sum_simplex_mul {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) (c : ℝ) : ∑ θ, b θ * c = c := by
  rw [← Finset.sum_mul, hb.2, one_mul]

theorem summable_bdd_pmf {Z : Type*} (q : PMF Z) (φ : Z → ℝ) (C : ℝ) (hC : ∀ z, |φ z| ≤ C) :
    Summable fun z => (q z).toReal * φ z := summable_mul q ⟨C, hC⟩

/-- **Adaptive Jensen inequality** (generic form). Let `G` be bounded on the simplex and concave
under one step of Bayesian updating. If every terminal payoff `F(h ++ ext)` is at most `G` of the
posterior after `ext`, then the expected terminal payoff after at most `k` further experiments
chosen by any sender strategy is at most `G(b)`. -/
theorem adaptive_jensen (σs : SenderStrategy Θ) (t : ℕ) (G : (Θ → ℝ) → ℝ) (CG : ℝ)
    (hGb : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ CG)
    (hG : ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ)
    (F : Hist Θ → ℝ) (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) :
    ∀ (k : ℕ) (h : Hist Θ) (b : Θ → ℝ), b ∈ stdSimplex ℝ Θ →
      (∀ ext : Hist Θ, postList b ext ∈ stdSimplex ℝ Θ → F (h ++ ext) ≤ G (postList b ext)) →
      ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ G b := by
  intro k
  induction k with
  | zero =>
    intro h b hb hterm
    simp only [SenderStrategy.addRun, expect_pure]
    rw [sum_simplex_mul hb]
    have := hterm [] (by rw [postList_nil]; exact hb)
    simpa [postList_nil] using this
  | succ k ih =>
    intro h b hb hterm
    have hFb : Bdd F := ⟨CF, hF⟩
    -- the continuation after choosing `o`
    set φ : Θ → Option (Experiment Θ) → ℝ := fun θ o => expect
      (match o with
        | none => PMF.pure h
        | some σ => (σ θ).bind fun s => σs.addRun θ t k (h ++ [(σ, s)])) F with hφ
    have hφb : ∀ θ o, |φ θ o| ≤ CF := fun θ o => abs_expect_le _ hF
    have hstep : ∀ θ, expect (σs.addRun θ t (k + 1) h) F = expect (σs.next t h) (φ θ) := by
      intro θ
      simp only [SenderStrategy.addRun]
      rw [expect_bind _ _ hFb]
      rfl
    simp_rw [hstep]
    unfold expect
    -- swap the finite sum over states and the series over choices
    have hswap : ∑ θ, b θ * ∑' o, (σs.next t h o).toReal * φ θ o =
        ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o := by
      simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hφb _))]
      rw [← Summable.tsum_finsetSum fun θ _ =>
        (summable_bdd_pmf _ _ CF (hφb θ)).mul_left (b θ)]
      refine tsum_congr fun o => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [hswap]
    -- each choice is bounded by `G b`
    have hchoice : ∀ o, ∑ θ, b θ * φ θ o ≤ G b := by
      intro o
      cases o with
      | none =>
        simp only [hφ, expect_pure]
        rw [sum_simplex_mul hb]
        simpa [postList_nil] using hterm [] (by rw [postList_nil]; exact hb)
      | some σ =>
        set Y : Θ → ℕ → ℝ := fun θ s => expect (σs.addRun θ t k (h ++ [(σ, s)])) F with hYdef
        have hYb : ∀ θ s, |Y θ s| ≤ CF := fun θ s => abs_expect_le _ hF
        have hφσ : ∀ θ, φ θ (some σ) = ∑' s, (σ θ s).toReal * Y θ s := by
          intro θ
          simp only [hφ]
          rw [expect_bind _ _ hFb]
          rfl
        simp_rw [hφσ]
        set P := probOut b σ
        have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hb σ
        -- swap
        have hsw : ∑ θ, b θ * ∑' s, (σ θ s).toReal * Y θ s =
            ∑' s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) := by
          simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hYb _))]
          rw [Summable.tsum_finsetSum fun θ _ =>
            (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)]
        rw [hsw]
        -- each outcome
        have hterm_s : ∀ s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) ≤ P s * G (postOf b σ s) := by
          intro s
          have hre : ∑ θ, b θ * ((σ θ s).toReal * Y θ s) =
              P s * ∑ θ, postOf b σ s θ * Y θ s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [← mul_assoc, ← probOut_mul_postOf hb σ s θ]
            ring
          rw [hre]
          by_cases hPs : P s = 0
          · rw [hPs, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hP0 s)
            refine ih (h ++ [(σ, s)]) (postOf b σ s) (postOf_simplex hb hPs) fun ext hext => ?_
            have := hterm ((σ, s) :: ext) (by rw [postList_cons]; exact hext)
            rw [postList_cons] at this
            simpa [List.append_assoc] using this
        have hsum1 : Summable fun s => ∑ θ, b θ * ((σ θ s).toReal * Y θ s) :=
          summable_sum fun θ _ => (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)
        have hsum2 : Summable fun s => P s * G (postOf b σ s) := by
          refine Summable.of_norm_bounded ((summable_probOut b σ).mul_right CG) fun s => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 s)]
          by_cases hPs : P s = 0
          · simp [P, hPs]
          · exact mul_le_mul_of_nonneg_left (hGb _ (postOf_simplex hb hPs)) (hP0 s)
        exact (hsum1.tsum_le_tsum hterm_s hsum2).trans (hG b hb σ)
    have hbound : ∀ o, |∑ θ, b θ * φ θ o| ≤ CF := by
      intro o
      calc |∑ θ, b θ * φ θ o| ≤ ∑ θ, |b θ * φ θ o| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ, b θ * CF := Finset.sum_le_sum fun θ _ => by
            rw [abs_mul, abs_of_nonneg (hb.1 θ)]
            exact mul_le_mul_of_nonneg_left (hφb θ o) (hb.1 θ)
        _ = CF := sum_simplex_mul hb CF
    calc ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o
        ≤ ∑' o, (σs.next t h o).toReal * G b :=
          (summable_bdd_pmf _ _ CF hbound).tsum_le_tsum
            (fun o => mul_le_mul_of_nonneg_left (hchoice o) ENNReal.toReal_nonneg)
            ((pmf_summable_toReal _).mul_right _)
      _ = G b := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

theorem abs_cavU_le [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    |E.cavU μ| ≤ usBound E := by
  obtain ⟨σ, -, hσ⟩ := cavU_attained E hμ
  have h1 : E.cavU μ ≤ usBound E := hσ ▸ expUBar_le_bound E σ
  have h2 : E.uBar μ ≤ E.cavU μ := uBar_le_cavU E hμ
  have h3 := abs_uBar_le E μ
  rw [abs_le] at h3 ⊢
  exact ⟨by linarith, h1⟩

/-- **Adaptive Jensen inequality for the commitment value.** If every terminal payoff after the
history `h` is at most the commitment value at the corresponding posterior, then for every sender
strategy the expected terminal payoff, under the belief `b` at `h`, is at most `cavU(b)`. -/
theorem contValue_le_cavU [Nonempty A] (E : Environment Θ A) (σs : SenderStrategy Θ) (t k : ℕ)
    (h : Hist Θ) (F : Hist Θ → ℝ) (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) (b : Θ → ℝ)
    (hb : b ∈ stdSimplex ℝ Θ)
    (hterm : ∀ ext : Hist Θ, postList b ext ∈ stdSimplex ℝ Θ →
      F (h ++ ext) ≤ E.cavU (postList b ext)) :
    ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ E.cavU b :=
  adaptive_jensen σs t E.cavU (usBound E) (fun μ hμ => abs_cavU_le E hμ)
    (fun μ hμ e => cavU_jensen E hμ e) F CF hF k h b hb hterm

end Infra

end SelectiveDisclosure


/-! Pointwise bounds on the sender's continuation values. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem bdd_const {X : Type*} (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

theorem expect_le_of_support {X : Type*} (q : PMF X) {f : X → ℝ} (hf : Bdd f) {c : ℝ}
    (h : ∀ x, q x ≠ 0 → f x ≤ c) : expect q f ≤ c := by
  have := expect_mono q hf (bdd_const c) h
  rwa [expect_const] at this

theorem le_expect_of_support {X : Type*} (q : PMF X) {f : X → ℝ} (hf : Bdd f) {c : ℝ}
    (h : ∀ x, q x ≠ 0 → c ≤ f x) : c ≤ expect q f := by
  have := expect_mono q (bdd_const c) hf h
  rwa [expect_const] at this

/-- the receiver sets reachable from the sender's experimenting node `(θ, t, h)` -/
theorem contExp_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) {h' : Hist Θ}
    (hh : σs.contExp θ t h h' ≠ 0) :
    ∃ hs D, h <+: hs ∧ hs.length ≤ h.length + (t + 1 - h.length) ∧
      ((∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ x ∈ hs, x.1 θ x.2 ≠ 0) ∧
      σs.addRun θ t (t + 1 - h.length) h hs ≠ 0 ∧ σs.disclose t hs D ≠ 0 ∧
      h' = disclosed hs D := by
  unfold SenderStrategy.contExp SenderStrategy.contDisc at hh
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hh
  obtain ⟨hs, hhs, hmem⟩ := hh
  rw [PMF.support_map] at hmem
  obtain ⟨D, hD, rfl⟩ := hmem
  rw [PMF.mem_support_iff] at hhs hD
  obtain ⟨h1, h2, h3⟩ := addRun_support σs θ t _ h hs hhs
  exact ⟨hs, D, h1, h2, h3, hhs, hD, rfl⟩

/-- **Pointwise continuation bound.** If, in state `θ`, every receiver set the sender can reach
from the experimenting node `(t, h)` (by disclosing a subset of a full history extending `h`
with at most `t + 1` pairs, all of positive probability in `θ`) gives the sender at most `c`,
then the expected continuation payoff of any sender strategy is at most `c`. -/
theorem expect_contExp_le (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (c : ℝ) (hb : ∀ hs D, h <+: hs → hs.length ≤ t + 1 → (∀ x ∈ hs, x.1 θ x.2 ≠ 0) →
      recvValue E α (disclosed hs D) ≤ c) :
    expect (σs.contExp θ t h) (recvValue E α) ≤ c := by
  refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
  obtain ⟨hs, D, h1, h2, h3, -, -, rfl⟩ := contExp_support σs θ t h hh
  exact hb hs D h1 (by omega) (h3 hpos)

/-- the continuation-value form of the pointwise bound -/
theorem contValueExp_le_of_pointwise (E : Environment Θ A) (α : ReceiverStrategy Θ A)
    (σs : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ)
    (hb0 : ∀ θ, 0 ≤ b θ) (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0) (c : Θ → ℝ)
    (hc : ∀ θ, b θ ≠ 0 → ∀ hs D, h <+: hs → hs.length ≤ t + 1 → (∀ x ∈ hs, x.1 θ x.2 ≠ 0) →
      recvValue E α (disclosed hs D) ≤ c θ) :
    contValueExp E σs α t h b ≤ ∑ θ, b θ * c θ := by
  unfold contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hθ : b θ = 0
  · simp [hθ]
  · exact mul_le_mul_of_nonneg_left
      (expect_contExp_le E α σs θ t h hlen (hpos θ hθ) (c θ) (hc θ hθ)) (hb0 θ)

/-- the disclosure-node form -/
theorem contValueDisc_le_of_pointwise (E : Environment Θ A) (α : ReceiverStrategy Θ A)
    (σs : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) (hb0 : ∀ θ, 0 ≤ b θ) (c : ℝ)
    (hc : ∀ D, recvValue E α (disclosed hs D) ≤ c) :
    contValueDisc E σs α t hs b ≤ (∑ θ, b θ) * c := by
  unfold contValueDisc
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hb0 θ)
  refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
  unfold SenderStrategy.contDisc at hh
  rw [← PMF.mem_support_iff, PMF.support_map] at hh
  obtain ⟨D, -, rfl⟩ := hh
  exact hc D

end Infra

end SelectiveDisclosure


/-! Belief-level continuation bound: if every receiver set reachable after an extension `ext` of
`h` is worth at most `G` of the posterior along `ext`, and `G` is a bounded function satisfying
Jensen's inequality for every experiment, any sender strategy's continuation value is at most
`G b`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem postList_simplex : ∀ (ext : Hist Θ) (b : Θ → ℝ), b ∈ stdSimplex ℝ Θ →
    (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ ext, x.1 θ x.2 ≠ 0) → postList b ext ∈ stdSimplex ℝ Θ := by
  intro ext
  induction ext with
  | nil => intro b hb _; simpa [postList_nil] using hb
  | cons x ext ih =>
    intro b hb ⟨θ, hθ, hx⟩
    rw [postList_cons]
    have hbpos : 0 < b θ := lt_of_le_of_ne (hb.1 θ) (Ne.symm hθ)
    have hxpos : 0 < (x.1 θ x.2).toReal :=
      ENNReal.toReal_pos (hx x (by simp)) (PMF.apply_ne_top _ _)
    have hP : 0 < probOut b x.1 x.2 := by
      unfold probOut
      exact lt_of_lt_of_le (mul_pos hbpos hxpos) (Finset.single_le_sum
        (f := fun θ => b θ * (x.1 θ x.2).toReal)
        (fun θ _ => mul_nonneg (hb.1 θ) ENNReal.toReal_nonneg) (Finset.mem_univ θ))
    refine ih _ (postOf_simplex hb hP.ne') ⟨θ, ?_, fun y hy => hx y (by simp [hy])⟩
    unfold postOf
    exact (div_pos (mul_pos hbpos hxpos) hP).ne'

theorem expect_congr_support {X : Type*} (q : PMF X) {f g : X → ℝ}
    (h : ∀ x, q x ≠ 0 → f x = g x) : expect q f = expect q g := by
  unfold expect
  refine tsum_congr fun x => ?_
  by_cases hx : q x = 0
  · simp [hx]
  · rw [h x hx]

/-- **Belief-level continuation bound.** -/
theorem contValueExp_le_G (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ CG)
    (hG : ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ)
    (hterm : ∀ (ext : Hist Θ) (D : Finset ℕ), (h ++ ext).length ≤ t + 1 →
      (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ h ++ ext, x.1 θ x.2 ≠ 0) → postList b ext ∈ stdSimplex ℝ Θ →
      recvValue E α (disclosed (h ++ ext) D) ≤ G (postList b ext)) :
    contValueExp E σs α t h b ≤ G b := by
  classical
  set k := t + 1 - h.length
  let C : Hist Θ → Prop := fun hs => h <+: hs ∧ hs.length ≤ t + 1 ∧
    ∃ θ, b θ ≠ 0 ∧ ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  let F : Hist Θ → ℝ := fun hs =>
    if C hs then expect (σs.contDisc t hs) (recvValue E α) else -CG
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb b hb)
  have hF : ∀ x, |F x| ≤ max (usBound E) CG := by
    intro x
    simp only [F]
    split_ifs
    · exact (abs_expect_le _ (abs_recvValue_le E α)).trans (le_max_left _ _)
    · rw [abs_neg, abs_of_nonneg hCG]; exact le_max_right _ _
  have hstep : contValueExp E σs α t h b = ∑ θ, b θ * expect (σs.addRun θ t k h) F := by
    unfold contValueExp
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hθ : b θ = 0
    · simp [hθ]
    congr 1
    unfold SenderStrategy.contExp
    rw [expect_bind _ _ (bdd_recvValue E α)]
    refine expect_congr_support _ fun hs hhs => ?_
    obtain ⟨h1, h2, h3⟩ := addRun_support σs θ t _ h hs hhs
    have hC : C hs := ⟨h1, by omega, θ, hθ, h3 (hpos θ hθ)⟩
    simp only [F, if_pos hC]
  rw [hstep]
  refine adaptive_jensen σs t G CG hGb hG F _ hF k h b hb fun ext hext => ?_
  simp only [F]
  split_ifs with hC
  · refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
    unfold SenderStrategy.contDisc at hh
    rw [← PMF.mem_support_iff, PMF.support_map] at hh
    obtain ⟨D, -, rfl⟩ := hh
    exact hterm ext D hC.2.1 hC.2.2 hext
  · have := hGb _ hext
    rw [abs_le] at this
    linarith [this.1]

end Infra

end SelectiveDisclosure


/-! History-indexed adaptive Jensen inequality: the bound `G h μ` may depend on the history as well
as on the belief. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- **Adaptive Jensen inequality** (generic form). Let `G` be bounded on the simplex and concave
under one step of Bayesian updating. If every terminal payoff `F(h ++ ext)` is at most `G` of the
posterior after `ext`, then the expected terminal payoff after at most `k` further experiments
chosen by any sender strategy is at most `G(b)`. -/
theorem adaptive_jensenH (σs : SenderStrategy Θ) (t : ℕ) (h0 : Hist Θ) (L : ℕ)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ)
    (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h0 <+: h' → h'.length < L → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, (∑ θ, μ θ * (e θ s).toReal) * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
    (F : Hist Θ → ℝ) (CF : ℝ) (hF : ∀ x, |F x| ≤ CF) :
    ∀ (k : ℕ) (h : Hist Θ) (b : Θ → ℝ), h0 <+: h → h.length + k ≤ L → b ∈ stdSimplex ℝ Θ →
      (∀ ext : Hist Θ, postList b ext ∈ stdSimplex ℝ Θ → F (h ++ ext) ≤ G (h ++ ext) (postList b ext)) →
      ∑ θ, b θ * expect (σs.addRun θ t k h) F ≤ G h b := by
  intro k
  induction k with
  | zero =>
    intro h b hpre hL hb hterm
    simp only [SenderStrategy.addRun, expect_pure]
    rw [sum_simplex_mul hb]
    have := hterm [] (by rw [postList_nil]; exact hb)
    simpa [postList_nil] using this
  | succ k ih =>
    intro h b hpre hL hb hterm
    have hFb : Bdd F := ⟨CF, hF⟩
    -- the continuation after choosing `o`
    set φ : Θ → Option (Experiment Θ) → ℝ := fun θ o => expect
      (match o with
        | none => PMF.pure h
        | some σ => (σ θ).bind fun s => σs.addRun θ t k (h ++ [(σ, s)])) F with hφ
    have hφb : ∀ θ o, |φ θ o| ≤ CF := fun θ o => abs_expect_le _ hF
    have hstep : ∀ θ, expect (σs.addRun θ t (k + 1) h) F = expect (σs.next t h) (φ θ) := by
      intro θ
      simp only [SenderStrategy.addRun]
      rw [expect_bind _ _ hFb]
      rfl
    simp_rw [hstep]
    unfold expect
    -- swap the finite sum over states and the series over choices
    have hswap : ∑ θ, b θ * ∑' o, (σs.next t h o).toReal * φ θ o =
        ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o := by
      simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hφb _))]
      rw [← Summable.tsum_finsetSum fun θ _ =>
        (summable_bdd_pmf _ _ CF (hφb θ)).mul_left (b θ)]
      refine tsum_congr fun o => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [hswap]
    -- each choice is bounded by `G b`
    have hchoice : ∀ o, ∑ θ, b θ * φ θ o ≤ G h b := by
      intro o
      cases o with
      | none =>
        simp only [hφ, expect_pure]
        rw [sum_simplex_mul hb]
        simpa [postList_nil] using hterm [] (by rw [postList_nil]; exact hb)
      | some σ =>
        set Y : Θ → ℕ → ℝ := fun θ s => expect (σs.addRun θ t k (h ++ [(σ, s)])) F with hYdef
        have hYb : ∀ θ s, |Y θ s| ≤ CF := fun θ s => abs_expect_le _ hF
        have hφσ : ∀ θ, φ θ (some σ) = ∑' s, (σ θ s).toReal * Y θ s := by
          intro θ
          simp only [hφ]
          rw [expect_bind _ _ hFb]
          rfl
        simp_rw [hφσ]
        set P := probOut b σ
        have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hb σ
        -- swap
        have hsw : ∑ θ, b θ * ∑' s, (σ θ s).toReal * Y θ s =
            ∑' s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) := by
          simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hYb _))]
          rw [Summable.tsum_finsetSum fun θ _ =>
            (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)]
        rw [hsw]
        -- each outcome
        have hterm_s : ∀ s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) ≤ P s * G (h ++ [(σ, s)]) (postOf b σ s) := by
          intro s
          have hre : ∑ θ, b θ * ((σ θ s).toReal * Y θ s) =
              P s * ∑ θ, postOf b σ s θ * Y θ s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun θ _ => ?_
            rw [← mul_assoc, ← probOut_mul_postOf hb σ s θ]
            ring
          rw [hre]
          by_cases hPs : P s = 0
          · rw [hPs, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hP0 s)
            refine ih (h ++ [(σ, s)]) (postOf b σ s) (hpre.trans (List.prefix_append _ _))
              (by simp; omega) (postOf_simplex hb hPs) fun ext hext => ?_
            have := hterm ((σ, s) :: ext) (by rw [postList_cons]; exact hext)
            rw [postList_cons] at this
            simpa [List.append_assoc] using this
        have hsum1 : Summable fun s => ∑ θ, b θ * ((σ θ s).toReal * Y θ s) :=
          summable_sum fun θ _ => (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)
        have hsum2 : Summable fun s => P s * G (h ++ [(σ, s)]) (postOf b σ s) := by
          refine Summable.of_norm_bounded ((summable_probOut b σ).mul_right CG) fun s => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 s)]
          by_cases hPs : P s = 0
          · simp [P, hPs]
          · exact mul_le_mul_of_nonneg_left (hGb _ _ (postOf_simplex hb hPs)) (hP0 s)
        exact (hsum1.tsum_le_tsum hterm_s hsum2).trans (hG h hpre (by omega) b hb σ)
    have hbound : ∀ o, |∑ θ, b θ * φ θ o| ≤ CF := by
      intro o
      calc |∑ θ, b θ * φ θ o| ≤ ∑ θ, |b θ * φ θ o| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ, b θ * CF := Finset.sum_le_sum fun θ _ => by
            rw [abs_mul, abs_of_nonneg (hb.1 θ)]
            exact mul_le_mul_of_nonneg_left (hφb θ o) (hb.1 θ)
        _ = CF := sum_simplex_mul hb CF
    calc ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o
        ≤ ∑' o, (σs.next t h o).toReal * G h b :=
          (summable_bdd_pmf _ _ CF hbound).tsum_le_tsum
            (fun o => mul_le_mul_of_nonneg_left (hchoice o) ENNReal.toReal_nonneg)
            ((pmf_summable_toReal _).mul_right _)
      _ = G h b := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]


/-- **History-indexed continuation bound.** -/
theorem contValueExp_le_GH (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h <+: h' → h'.length < t + 1 → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, (∑ θ, μ θ * (e θ s).toReal) * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
    (hterm : ∀ (ext : Hist Θ) (D : Finset ℕ), (h ++ ext).length ≤ t + 1 →
      (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ h ++ ext, x.1 θ x.2 ≠ 0) → postList b ext ∈ stdSimplex ℝ Θ →
      recvValue E α (disclosed (h ++ ext) D) ≤ G (h ++ ext) (postList b ext)) :
    contValueExp E σs α t h b ≤ G h b := by
  classical
  set k := t + 1 - h.length
  let C : Hist Θ → Prop := fun hs => h <+: hs ∧ hs.length ≤ t + 1 ∧
    ∃ θ, b θ ≠ 0 ∧ ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  let F : Hist Θ → ℝ := fun hs =>
    if C hs then expect (σs.contDisc t hs) (recvValue E α) else -CG
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb h b hb)
  have hF : ∀ x, |F x| ≤ max (usBound E) CG := by
    intro x
    simp only [F]
    split_ifs
    · exact (abs_expect_le _ (abs_recvValue_le E α)).trans (le_max_left _ _)
    · rw [abs_neg, abs_of_nonneg hCG]; exact le_max_right _ _
  have hstep : contValueExp E σs α t h b = ∑ θ, b θ * expect (σs.addRun θ t k h) F := by
    unfold contValueExp
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hθ : b θ = 0
    · simp [hθ]
    congr 1
    unfold SenderStrategy.contExp
    rw [expect_bind _ _ (bdd_recvValue E α)]
    refine expect_congr_support _ fun hs hhs => ?_
    obtain ⟨h1, h2, h3⟩ := addRun_support σs θ t _ h hs hhs
    have hC : C hs := ⟨h1, by omega, θ, hθ, h3 (hpos θ hθ)⟩
    simp only [F, if_pos hC]
  rw [hstep]
  refine adaptive_jensenH σs t h (t + 1) G CG hGb hG F _ hF k h b (List.prefix_refl _) (by omega) hb
    fun ext hext => ?_
  simp only [F]
  split_ifs with hC
  · refine expect_le_of_support _ (bdd_recvValue E α) fun h' hh => ?_
    unfold SenderStrategy.contDisc at hh
    rw [← PMF.mem_support_iff, PMF.support_map] at hh
    obtain ⟨D, -, rfl⟩ := hh
    exact hterm ext D hC.2.1 hC.2.2 hext
  · have := hGb (h ++ ext) _ hext
    rw [abs_le] at this
    linarith [this.1]


end Infra

end SelectiveDisclosure

open MeasureTheory SelectiveDisclosure SelectiveDisclosure.Infra in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h <+: h' → h'.length < t + 1 → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, (∑ θ, μ θ * (e θ s).toReal) * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
    (hterm : ∀ (ext : Hist Θ) (D : Finset ℕ), (h ++ ext).length ≤ t + 1 →
      (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ h ++ ext, x.1 θ x.2 ≠ 0) →
      ext.foldl (fun μ x => postOf μ x.1 x.2) b ∈ stdSimplex ℝ Θ →
      recvValue E α (disclosed (h ++ ext) D) ≤
        G (h ++ ext) (ext.foldl (fun μ x => postOf μ x.1 x.2) b)) :
    contValueExp E σs α t h b ≤ G h b :=
  Infra.contValueExp_le_GH E α σs t h hlen b hb hpos G CG hGb hG hterm
