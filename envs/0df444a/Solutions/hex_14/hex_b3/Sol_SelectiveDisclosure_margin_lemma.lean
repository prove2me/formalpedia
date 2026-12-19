-- Prove2me | solution 1 for SelectiveDisclosure.margin_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:51:29.094938+00:00
-- url     : https://prove2.me/submissions/279aeda6-98ee-4e8b-8a86-60684b82355c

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


/-! Region decomposition: every Bayes-plausible distribution of beliefs is weakly improved by a
finitely supported one that puts one barycentre in each best-reply region. Hence the unique optimal
experiment is finitely supported. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

section Regions

variable (E : Environment Θ A)

/-- lexicographic key `(uˢ(a), index of a)` -/
noncomputable def akey (a : A) : ℝ ×ₗ ℕ := toLex (E.us a, ((Fintype.equivFin A) a : ℕ))

theorem akey_inj : Function.Injective (akey E) := by
  intro a a' h
  have h2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  simp only [akey, ofLex_toLex] at h2
  exact (Fintype.equivFin A).injective (Fin.ext h2)

theorem akey_lt_of_us_lt {a a' : A} (h : E.us a < E.us a') : akey E a < akey E a' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- `S_a`: the beliefs at which `a` is the key-maximal receiver best reply -/
def region (a : A) : Set (Belief Θ) :=
  {π | a ∈ E.Astar (π : Θ → ℝ) ∧ ∀ a', akey E a < akey E a' → a' ∉ E.Astar (π : Θ → ℝ)}

theorem measurableSet_region (a : A) : MeasurableSet (region E a) := by
  have : region E a = {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} ∩
      ⋂ a' ∈ (Finset.univ.filter fun a' => akey E a < akey E a'),
        {π : Belief Θ | a' ∈ E.Astar (π : Θ → ℝ)}ᶜ := by
    ext π; simp [region]
  rw [this]
  exact (isClosed_astar E a).measurableSet.inter
    (Finset.measurableSet_biInter _ fun a' _ => (isClosed_astar E a').measurableSet.compl)

theorem region_disjoint : Pairwise (Function.onFun Disjoint (region E)) := by
  intro a a' hne
  refine Set.disjoint_left.2 fun π h1 h2 => ?_
  rcases lt_trichotomy (akey E a) (akey E a') with h | h | h
  · exact h1.2 a' h h2.1
  · exact hne (akey_inj E h)
  · exact h2.2 a h h1.1

theorem region_cover [Nonempty A] (π : Belief Θ) : ∃ a, π ∈ region E a := by
  classical
  have hne : (Finset.univ.filter fun a => a ∈ E.Astar (π : Θ → ℝ)).Nonempty := by
    obtain ⟨a, ha⟩ := astar_nonempty E (π : Θ → ℝ)
    exact ⟨a, by simpa using ha⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (akey E) hne
  refine ⟨a, by simpa using ha, fun a' hlt ha' => ?_⟩
  exact absurd (hmax a' (by simpa using ha')) (not_le.2 hlt)

theorem iUnion_region [Nonempty A] : ⋃ a, region E a = Set.univ :=
  Set.eq_univ_of_forall fun π => Set.mem_iUnion.2 (region_cover E π)

theorem uBar_region [Nonempty A] {a : A} {π : Belief Θ} (h : π ∈ region E a) :
    E.uBar (π : Θ → ℝ) = E.us a := by
  obtain ⟨a0, ha0, he⟩ := uBar_mem E (π : Θ → ℝ)
  refine le_antisymm ?_ (us_le_uBar E h.1)
  rw [← he]
  by_contra hc; push_neg at hc
  exact h.2 a0 (akey_lt_of_us_lt E hc) ha0

end Regions

section Integrability

theorem integrable_coord (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) :
    Integrable (fun π : Belief Θ => (π : Θ → ℝ) θ) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem measurable_uBar [Nonempty A] (E : Environment Θ A) :
    Measurable fun π : Belief Θ => E.uBar (π : Θ → ℝ) :=
  measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet

theorem integrable_uBar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) :
    Integrable (fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (measurable_uBar E).aestronglyMeasurable (usBound E)
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)

theorem integrable_recvPayoff (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) (a : A) :
    Integrable (fun π : Belief Θ => E.recvPayoff (π : Θ → ℝ) a) (σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  exact integrable_finsetSum _ fun θ _ => (integrable_coord σ θ).mul_const _

end Integrability

section Decomp

variable [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))

/-- `m_a = σ(S_a)` -/
noncomputable def mass (a : A) : ENNReal := (σ : Measure (Belief Θ)) (region E a)

theorem sum_mass : ∑ a, mass E σ a = 1 := by
  unfold mass
  have := measure_biUnion_finset (μ := (σ : Measure (Belief Θ))) (s := Finset.univ)
    (f := region E) ((region_disjoint E).set_pairwise _) (fun a _ => measurableSet_region E a)
  rw [← this]; simp only [Finset.mem_univ, Set.iUnion_true]; rw [iUnion_region, measure_univ]

theorem mass_ne_top (a : A) : mass E σ a ≠ ⊤ := measure_ne_top _ _

/-- the barycentre of `σ` on `S_a` (the prior if `S_a` is null) -/
noncomputable def bary (a : A) (θ : Θ) : ℝ :=
  if mass E σ a = 0 then E.π0 θ
  else (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal

theorem mass_mul_bary (a : A) (θ : Θ) :
    (mass E σ a).toReal * bary E σ a θ =
      ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) := by
  unfold bary
  split_ifs with h
  · rw [h, setIntegral_measure_zero _ h]; simp
  · have : (mass E σ a).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h, mass_ne_top E σ a⟩
    field_simp

theorem setIntegral_sum_coord (a : A) :
    ∑ θ, ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) = (mass E σ a).toReal := by
  rw [← integral_finsetSum _ fun θ _ => (integrable_coord σ θ).integrableOn]
  have : ∀ π : Belief Θ, ∑ θ, (π : Θ → ℝ) θ = 1 := fun π => π.2.2
  simp_rw [this]
  rw [setIntegral_const, smul_eq_mul, mul_one]; rfl

theorem bary_mem (a : A) : bary E σ a ∈ stdSimplex ℝ Θ := by
  by_cases h : mass E σ a = 0
  · have : bary E σ a = E.π0 := by funext θ; simp [bary, h]
    rw [this]; exact prior_simplex E
  · have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
    have hb : ∀ θ, bary E σ a θ =
        (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal :=
      fun θ => by simp [bary, h]
    refine ⟨fun θ => ?_, ?_⟩
    · rw [hb]
      exact div_nonneg (setIntegral_nonneg (measurableSet_region E a) fun π _ => π.2.1 θ) hm.le
    · simp_rw [hb]
      rw [← Finset.sum_div, setIntegral_sum_coord, div_self hm.ne']

/-- the barycentre as a belief -/
noncomputable def baryB (a : A) : Belief Θ := ⟨bary E σ a, bary_mem E σ a⟩

theorem recvPayoff_bary (a a' : A) :
    (mass E σ a).toReal * E.recvPayoff (bary E σ a) a' =
      ∫ π in region E a, E.recvPayoff (π : Θ → ℝ) a' ∂(σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum, integral_finsetSum _ fun θ _ =>
    ((integrable_coord σ θ).mul_const _).integrableOn]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc, mass_mul_bary, integral_mul_const]

theorem astar_bary (a : A) (h : mass E σ a ≠ 0) : a ∈ E.Astar (bary E σ a) := by
  intro a'
  have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
  refine le_of_mul_le_mul_left ?_ hm
  rw [recvPayoff_bary, recvPayoff_bary]
  exact setIntegral_mono_on (integrable_recvPayoff E σ a').integrableOn
    (integrable_recvPayoff E σ a).integrableOn (measurableSet_region E a) fun π hπ => hπ.1 a'

/-- the law of the barycentres -/
noncomputable def massPMF : PMF A := PMF.ofFintype (mass E σ) (sum_mass E σ)

theorem massPMF_apply (a : A) : massPMF E σ a = mass E σ a := rfl

/-- the finitely supported improvement `Σ_a m_a δ_{b_a}` -/
noncomputable def decomp : ProbabilityMeasure (Belief Θ) :=
  ofPMF ((massPMF E σ).map (baryB E σ))

theorem integral_region_sum {f : Belief Θ → ℝ} (hf : Integrable f (σ : Measure (Belief Θ))) :
    ∑ a, ∫ π in region E a, f π ∂(σ : Measure (Belief Θ)) = ∫ π, f π ∂(σ : Measure (Belief Θ)) := by
  rw [← integral_iUnion_fintype (measurableSet_region E) (region_disjoint E)
    (fun a => hf.integrableOn), iUnion_region E, setIntegral_univ]

theorem decomp_bp (hσ : E.BayesPlausible σ) : E.BayesPlausible (decomp E σ) := by
  refine bayesPlausible_ofPMF E _ fun θ => ?_
  rw [expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype]
  show ∑ a, (mass E σ a).toReal * bary E σ a θ = E.π0 θ
  simp_rw [mass_mul_bary]
  rw [integral_region_sum E σ (integrable_coord σ θ), hσ θ]

theorem decomp_ge : E.expUBar σ ≤ E.expUBar (decomp E σ) := by
  unfold decomp
  rw [expUBar_ofPMF, expect_map _ _ ⟨usBound E, fun π => abs_uBar_le E _⟩, expect_fintype]
  unfold Environment.expUBar
  rw [← integral_region_sum E σ (integrable_uBar E σ)]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Function.comp, massPMF_apply, baryB]
  have hS : ∫ π in region E a, E.uBar (π : Θ → ℝ) ∂(σ : Measure (Belief Θ)) =
      (mass E σ a).toReal * E.us a := by
    rw [setIntegral_congr_fun (measurableSet_region E a) (fun π hπ => uBar_region E hπ),
      setIntegral_const, smul_eq_mul]; rfl
  rw [hS]
  by_cases h : mass E σ a = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (us_le_uBar E (astar_bary E σ a h)) ENNReal.toReal_nonneg

/-- **The unique optimal experiment is finitely supported**: it equals the law of finitely many
barycentres `b_a`, each having `a` as a receiver best reply whenever it carries mass. -/
theorem unique_optimal_finite {σstar : ProbabilityMeasure (Belief Θ)}
    (hA2 : E.IsUniqueOptimal σstar) :
    ∃ (q : PMF A) (b : A → Belief Θ), (∀ a, q a ≠ 0 → a ∈ E.Astar (b a : Θ → ℝ)) ∧
      σstar = ofPMF (q.map b) := by
  refine ⟨massPMF E σstar, baryB E σstar, fun a ha => astar_bary E σstar a ha, ?_⟩
  have hbp := decomp_bp E σstar hA2.1.1
  have hge := decomp_ge E σstar
  have hle := le_Vbar E (decomp E σstar) hbp
  rw [hA2.1.2] at hge
  exact (hA2.2 _ ⟨hbp, le_antisymm hle hge⟩).symm

end Decomp

end Infra

end SelectiveDisclosure


/-! Perturbing beliefs toward strict receiver incentives (Assumption 1). -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the convex combination `(1 - κ) π + κ π'` of two beliefs -/
noncomputable def mixB (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) : Belief Θ :=
  ⟨fun θ => (1 - κ) * (π : Θ → ℝ) θ + κ * (π' : Θ → ℝ) θ,
   fun θ => add_nonneg (mul_nonneg (by linarith) (π.2.1 θ)) (mul_nonneg hκ0 (π'.2.1 θ)),
   by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    show (1 - κ) * ∑ i, π.1 i + κ * ∑ i, π'.1 i = 1
    rw [π.2.2, π'.2.2]; ring⟩

theorem mixB_apply (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) (θ : Θ) :
    (mixB κ hκ0 hκ1 π π' : Θ → ℝ) θ = (1 - κ) * (π : Θ → ℝ) θ + κ * (π' : Θ → ℝ) θ := rfl

theorem recvPayoff_mixB (E : Environment Θ A) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (π π' : Belief Θ) (a : A) :
    E.recvPayoff (mixB κ hκ0 hκ1 π π' : Θ → ℝ) a =
      (1 - κ) * E.recvPayoff (π : Θ → ℝ) a + κ * E.recvPayoff (π' : Θ → ℝ) a := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mixB_apply]; ring

/-- mixing a belief where `a` is optimal with one where `a` is the unique best reply makes `a`
the unique best reply -/
theorem astar_mixB (E : Environment Θ A) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 0 < κ)
    {π π' : Belief Θ} {a : A} (ha : a ∈ E.Astar (π : Θ → ℝ))
    (h' : E.Astar (π' : Θ → ℝ) = {a}) : E.Astar (mixB κ hκ0 hκ1 π π' : Θ → ℝ) = {a} := by
  have ha' : a ∈ E.Astar (π' : Θ → ℝ) := by rw [h']; rfl
  ext a'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hn : a' ∉ E.Astar (π' : Θ → ℝ) := by rw [h']; exact hne
    simp only [Environment.Astar, Set.mem_setOf_eq, not_forall, not_le] at hn
    obtain ⟨a'', h''⟩ := hn
    have h1 := ha' a''
    have h2 := ha a'
    have h3 := h a
    rw [recvPayoff_mixB, recvPayoff_mixB] at h3
    nlinarith
  · rintro rfl
    intro a''
    rw [recvPayoff_mixB, recvPayoff_mixB]
    have h1 := ha a''
    have h2 := ha' a''
    nlinarith

theorem dist_mixB_le (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) :
    dist (mixB κ hκ0 hκ1 π π') π ≤ κ := by
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff hκ0).2 fun θ => ?_
  show dist ((1 - κ) * π.1 θ + κ * π'.1 θ) (π.1 θ) ≤ κ
  rw [Real.dist_eq]
  have e : (1 - κ) * π.1 θ + κ * π'.1 θ - π.1 θ = κ * (π'.1 θ - π.1 θ) := by ring
  rw [e, abs_mul, abs_of_nonneg hκ0]
  have h0 := π.2.1 θ
  have h0' := π'.2.1 θ
  have h1 : π.1 θ ≤ 1 := (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  have h1' : π'.1 θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π'.2.1 θ') (Finset.mem_univ θ)).trans_eq π'.2.2
  have : |π'.1 θ - π.1 θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

theorem exists_prior_lb (E : Environment Θ A) : ∃ ℓ > 0, ℓ ≤ 1 ∧ ∀ θ, ℓ ≤ E.π0 θ := by
  obtain ⟨θ0, -⟩ := E.prior.support_nonempty
  obtain ⟨θm, -, hm⟩ := Finset.exists_min_image Finset.univ E.π0 ⟨θ0, Finset.mem_univ _⟩
  refine ⟨E.π0 θm, ENNReal.toReal_pos (E.prior_pos θm) (PMF.apply_ne_top _ _), ?_,
    fun θ => hm θ (Finset.mem_univ _)⟩
  have := (prior_simplex E)
  exact (Finset.single_le_sum (fun θ _ => this.1 θ) (Finset.mem_univ θm)).trans_eq this.2

theorem pmf_sum_fintype {Z : Type*} [Fintype Z] (q : PMF Z) : ∑ z, q z = 1 := by
  rw [← tsum_fintype (L := .unconditional _)]; exact q.tsum_coe

end Infra

end SelectiveDisclosure


/-! Lemma 3: perturbing the optimal experiment to make every receiver reply strict. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- weights `η` on the compensating belief and `(1-η) q_a` on the perturbed support points -/
noncomputable def optW (η : ℝ) (q : PMF A) : Option A → ENNReal
  | none => ENNReal.ofReal η
  | some a => ENNReal.ofReal ((1 - η) * (q a).toReal)

theorem sum_optW_some {η : ℝ} (h1 : η ≤ 1) (q : PMF A) :
    ∑ a, optW η q (some a) = ENNReal.ofReal (1 - η) := by
  simp only [optW]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (by linarith) ENNReal.toReal_nonneg),
    ← Finset.mul_sum, pmf_fintype_sum_toReal, mul_one]

theorem sum_optW {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (q : PMF A) : ∑ x, optW η q x = 1 := by
  rw [Fintype.sum_option, sum_optW_some h1]
  show ENNReal.ofReal η + _ = 1
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

noncomputable def qOpt {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (q : PMF A) : PMF (Option A) :=
  PMF.ofFintype (optW η q) (sum_optW h0 h1 q)

theorem induces_ofPMF_iff (p : PMF (Belief Θ)) (π : Belief Θ) : Induces (ofPMF p) π ↔ p π ≠ 0 := by
  unfold Induces ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton π)]

theorem lemma_3_main [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (astar : Belief Θ → A) (hastar : ∀ π : Belief Θ, E.IsSenderPreferred (π : Θ → ℝ) (astar π))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ σε : ProbabilityMeasure (Belief Θ), E.BayesPlausible σε ∧
      ∃ πε : Belief Θ → Belief Θ,
        (∀ π : Belief Θ, Induces σstar π →
          dist (πε π) π < ε ∧ Induces σε (πε π) ∧ E.Astar (πε π : Θ → ℝ) = {astar π}) ∧
        1 - ε < ((σε : Measure (Belief Θ)) (πε '' {π | Induces σstar π})).toReal := by
  classical
  obtain ⟨q, b, hqb, hσ⟩ := unique_optimal_finite E hA2
  have hbp := hA2.1.1
  have hbpq : ∀ θ, ∑ a, (q a).toReal * (b a : Θ → ℝ) θ = E.π0 θ := by
    intro θ
    have h := hbp θ
    rw [hσ] at h
    unfold ofPMF at h
    simp only [ProbabilityMeasure.coe_mk] at h
    rw [integral_pmf _ ⟨1, fun π => coord_abs_le π θ⟩,
      expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype] at h
    exact h
  have hsupp : ∀ a, q a ≠ 0 → Induces σstar (b a) := by
    intro a ha
    rw [hσ, induces_ofPMF_iff]
    exact (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩)
  have hpB : ∀ π : Belief Θ, ∃ π' : Belief Θ, E.Astar (π' : Θ → ℝ) = {astar π} := fun π => by
    obtain ⟨π', hπ', -, h⟩ := hA1 (astar π) π π.2 (hastar π).1
    exact ⟨⟨π', hπ'⟩, h⟩
  choose pB hpB using hpB
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ⟩ := exists_prior_lb E
  obtain ⟨η, hη0, hη1, hηε, hηeq⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η < ε ∧ η = η :=
    ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), rfl⟩
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, κ = ℓ * η ∧ 0 < κ := ⟨ℓ * η, rfl, mul_pos hℓ0 hη0⟩
  have hκ1 : κ ≤ 1 := by rw [hκ]; nlinarith
  have hκη : κ ≤ η := by rw [hκ]; nlinarith
  let πε : Belief Θ → Belief Θ := fun π => mixB κ hκ0.le hκ1 π (pB π)
  let ρ : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (pB (b a) : Θ → ℝ) θ
  let S : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (πε (b a) : Θ → ℝ) θ
  have hS : ∀ θ, S θ = (1 - κ) * E.π0 θ + κ * ρ θ := by
    intro θ
    simp only [S, ρ, πε, mixB_apply]
    rw [← hbpq θ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hρ0 : ∀ θ, 0 ≤ ρ θ := fun θ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ((pB (b a)).2.1 θ)
  have hρ1 : ∀ θ, ρ θ ≤ 1 := by
    intro θ
    calc ρ θ ≤ ∑ a, (q a).toReal * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun θ' _ => (pB (b a)).2.1 θ') (Finset.mem_univ θ)).trans_eq
              (pB (b a)).2.2) ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact pmf_fintype_sum_toReal q
  have hρs : ∑ θ, ρ θ = 1 := by
    simp only [ρ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ a, ∑ θ, (pB (b a) : Θ → ℝ) θ = 1 := fun a => (pB (b a)).2.2
    simp_rw [this, mul_one]
    exact pmf_fintype_sum_toReal q
  have hπ0s : ∑ θ, E.π0 θ = 1 := (prior_simplex E).2
  let νf : Θ → ℝ := fun θ => (E.π0 θ - (1 - η) * S θ) / η
  have hν0 : ∀ θ, 0 ≤ νf θ := by
    intro θ
    refine div_nonneg ?_ hη0.le
    rw [hS]
    have h1 : η * ℓ ≤ η * E.π0 θ := mul_le_mul_of_nonneg_left (hℓ θ) hη0.le
    have h2 : (1 - η) * κ * ρ θ ≤ κ := by
      have : (1 - η) * ρ θ ≤ 1 := by nlinarith [hρ0 θ, hρ1 θ]
      nlinarith
    have h3 : 0 ≤ κ * (1 - η) * E.π0 θ :=
      mul_nonneg (mul_nonneg hκ0.le (by linarith)) (le_trans hℓ0.le (hℓ θ))
    rw [hκ] at h2 h3 ⊢
    nlinarith
  have hνs : ∑ θ, νf θ = 1 := by
    simp only [νf]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hS]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ0s, hρs]
    field_simp
    ring
  let ν : Belief Θ := ⟨νf, hν0, hνs⟩
  let g : Option A → Belief Θ := fun x => x.elim ν (fun a => πε (b a))
  let qO := qOpt hη0.le (by linarith) q
  have hqO_some : ∀ a, qO (some a) = ENNReal.ofReal ((1 - η) * (q a).toReal) := fun a => rfl
  have hqO_none : qO none = ENNReal.ofReal η := rfl
  refine ⟨ofPMF (qO.map g), ?_, πε, fun π hπ => ?_, ?_⟩
  · refine bayesPlausible_ofPMF E _ fun θ => ?_
    rw [expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype, Fintype.sum_option]
    simp only [Function.comp, hqO_none, hqO_some]
    rw [ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (ENNReal.ofReal ((1 - η) * (q a).toReal)).toReal * (g (some a) : Θ → ℝ) θ =
        (1 - η) * S θ := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [g, Option.elim]
      ring
    rw [hsum]
    show η * νf θ + (1 - η) * S θ = E.π0 θ
    simp only [νf]
    field_simp
    ring
  · obtain ⟨a, ha, rfl⟩ : ∃ a, q a ≠ 0 ∧ b a = π := by
      rw [hσ, induces_ofPMF_iff] at hπ
      obtain ⟨a, ha, h⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hπ)
      exact ⟨a, (PMF.mem_support_iff _ _).1 ha, h⟩
    refine ⟨lt_of_le_of_lt ((dist_mixB_le _ _ _ _ _).trans hκη) hηε, ?_, ?_⟩
    · rw [induces_ofPMF_iff]
      refine (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨some a, ?_, rfl⟩)
      rw [PMF.mem_support_iff, hqO_some, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (by linarith) (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))
    · exact astar_mixB E hκ0.le hκ1 hκ0 (hastar (b a)).1 (hpB (b a))
  · have hlow : ENNReal.ofReal (1 - η) ≤
        ((ofPMF (qO.map g) : ProbabilityMeasure (Belief Θ)) : Measure (Belief Θ))
          (πε '' {π | Induces σstar π}) := by
      unfold ofPMF
      simp only [ProbabilityMeasure.coe_mk]
      refine le_trans ?_ (PMF.toOuterMeasure_apply_le_toMeasure_apply _ _)
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, Fintype.sum_option,
        ← sum_optW_some (η := η) (by linarith) q]
      refine le_add_left (Finset.sum_le_sum fun a _ => ?_)
      by_cases ha : q a = 0
      · show ENNReal.ofReal ((1 - η) * (q a).toReal) ≤ _
        rw [ha, ENNReal.toReal_zero, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rw [Set.indicator_of_mem]
        · rfl
        · exact ⟨b a, hsupp a ha, rfl⟩
    have hfin := measure_ne_top
      ((ofPMF (qO.map g) : ProbabilityMeasure (Belief Θ)) : Measure (Belief Θ))
      (πε '' {π | Induces σstar π})
    have := ENNReal.toReal_mono hfin hlow
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith

end Infra

end SelectiveDisclosure


/-! A finitely supported, Bayes-plausible approximation of `σ*` with strict receiver replies. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem approx_strict [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (Q : PMF (Option A)) (g : Option A → Belief Θ) (w : Option A → ℝ),
      (∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) ∧
      (∀ x, Q x ≠ 0 → ∀ a ∈ E.Astar (g x : Θ → ℝ), w x ≤ E.us a) ∧
      (1 - η) * E.Vbar - η * ∑ a, |E.us a| ≤ ∑ x, (Q x).toReal * w x := by
  classical
  obtain ⟨q, b, hqb, hσ⟩ := unique_optimal_finite E hA2
  have hbp := hA2.1.1
  have hbpq : ∀ θ, ∑ a, (q a).toReal * (b a : Θ → ℝ) θ = E.π0 θ := by
    intro θ
    have h := hbp θ
    rw [hσ] at h
    unfold ofPMF at h
    simp only [ProbabilityMeasure.coe_mk] at h
    rw [integral_pmf _ ⟨1, fun π => coord_abs_le π θ⟩,
      expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype] at h
    exact h
  have hval : ∑ a, (q a).toReal * E.uBar (b a : Θ → ℝ) = E.Vbar := by
    have h := hA2.1.2
    rw [hσ, expUBar_ofPMF, expect_map _ _ ⟨_, fun π => abs_uBar_le E _⟩, expect_fintype] at h
    exact h
  have hpref : ∀ π : Belief Θ, ∃ a ∈ E.Astar (π : Θ → ℝ), E.us a = E.uBar (π : Θ → ℝ) :=
    fun π => uBar_mem E _
  choose astar hastarA hastarU using hpref
  have hpB : ∀ π : Belief Θ, ∃ π' : Belief Θ, E.Astar (π' : Θ → ℝ) = {astar π} := fun π => by
    obtain ⟨π', hπ', -, h⟩ := hA1 (astar π) π π.2 (hastarA π)
    exact ⟨⟨π', hπ'⟩, h⟩
  choose pB hpB using hpB
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ⟩ := exists_prior_lb E
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, κ = ℓ * η ∧ 0 < κ := ⟨ℓ * η, rfl, mul_pos hℓ0 hη0⟩
  have hκ1 : κ ≤ 1 := by rw [hκ]; nlinarith
  let πε : Belief Θ → Belief Θ := fun π => mixB κ hκ0.le hκ1 π (pB π)
  let ρ : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (pB (b a) : Θ → ℝ) θ
  let S : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (πε (b a) : Θ → ℝ) θ
  have hS : ∀ θ, S θ = (1 - κ) * E.π0 θ + κ * ρ θ := by
    intro θ
    simp only [S, ρ, πε, mixB_apply]
    rw [← hbpq θ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hρ0 : ∀ θ, 0 ≤ ρ θ := fun θ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ((pB (b a)).2.1 θ)
  have hρ1 : ∀ θ, ρ θ ≤ 1 := by
    intro θ
    calc ρ θ ≤ ∑ a, (q a).toReal * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun θ' _ => (pB (b a)).2.1 θ') (Finset.mem_univ θ)).trans_eq
              (pB (b a)).2.2) ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact pmf_fintype_sum_toReal q
  have hρs : ∑ θ, ρ θ = 1 := by
    simp only [ρ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ a, ∑ θ, (pB (b a) : Θ → ℝ) θ = 1 := fun a => (pB (b a)).2.2
    simp_rw [this, mul_one]
    exact pmf_fintype_sum_toReal q
  have hπ0s : ∑ θ, E.π0 θ = 1 := (prior_simplex E).2
  let νf : Θ → ℝ := fun θ => (E.π0 θ - (1 - η) * S θ) / η
  have hν0 : ∀ θ, 0 ≤ νf θ := by
    intro θ
    refine div_nonneg ?_ hη0.le
    rw [hS]
    have h1 : η * ℓ ≤ η * E.π0 θ := mul_le_mul_of_nonneg_left (hℓ θ) hη0.le
    have h2 : (1 - η) * κ * ρ θ ≤ κ := by
      have : (1 - η) * ρ θ ≤ 1 := by nlinarith [hρ0 θ, hρ1 θ]
      nlinarith
    have h3 : 0 ≤ κ * (1 - η) * E.π0 θ :=
      mul_nonneg (mul_nonneg hκ0.le (by linarith)) (le_trans hℓ0.le (hℓ θ))
    rw [hκ] at h2 h3 ⊢
    nlinarith
  have hνs : ∑ θ, νf θ = 1 := by
    simp only [νf]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hS]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ0s, hρs]
    field_simp
    ring
  let ν : Belief Θ := ⟨νf, hν0, hνs⟩
  let g : Option A → Belief Θ := fun x => x.elim ν (fun a => πε (b a))
  let qO := qOpt hη0.le (by linarith) q
  have hqO_some : ∀ a, qO (some a) = ENNReal.ofReal ((1 - η) * (q a).toReal) := fun a => rfl
  have hqO_none : qO none = ENNReal.ofReal η := rfl
  let w : Option A → ℝ := fun x => x.elim (-∑ a, |E.us a|) (fun a => E.uBar (b a : Θ → ℝ))
  refine ⟨qO, g, w, fun θ => ?_, fun x hx a ha => ?_, ?_⟩
  · rw [Fintype.sum_option, hqO_none, ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (qO (some a)).toReal * (g (some a) : Θ → ℝ) θ = (1 - η) * S θ := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hqO_some, ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [g, Option.elim]
      ring
    rw [hsum]
    show η * νf θ + (1 - η) * S θ = E.π0 θ
    simp only [νf]
    field_simp
    ring
  · cases x with
    | none =>
      show -∑ a, |E.us a| ≤ E.us a
      have := Finset.single_le_sum (fun a' _ => abs_nonneg (E.us a')) (Finset.mem_univ a)
      linarith [neg_abs_le (E.us a)]
    | some a0 =>
      have hA : E.Astar (g (some a0) : Θ → ℝ) = {astar (b a0)} :=
        astar_mixB E hκ0.le hκ1 hκ0 (hastarA (b a0)) (hpB (b a0))
      rw [hA] at ha
      rw [Set.mem_singleton_iff.1 ha, hastarU]
      exact le_refl _
  · rw [Fintype.sum_option, hqO_none, ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (qO (some a)).toReal * w (some a) = (1 - η) * E.Vbar := by
      rw [← hval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hqO_some, ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [w, Option.elim]
      ring
    rw [hsum]
    show _ ≤ η * (-∑ a, |E.us a|) + _
    linarith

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


/-! Jensen's inequality for one experiment, for any bounded concave function on the simplex
(countably many outcomes, via finite truncation and a remainder posterior). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- the remainder belief after removing the outcomes `s < n` -/
noncomputable def remB (μ : Θ → ℝ) (e : Experiment Θ) (n : ℕ) (θ : Θ) : ℝ :=
  if ∑ s ∈ Finset.range n, probOut μ e s < 1 then
    (μ θ - ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal) / (1 - ∑ s ∈ Finset.range n, probOut μ e s)
  else μ θ

theorem partial_term_le {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) (θ : Θ) :
    ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ μ θ := by
  calc ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ ∑' s, μ θ * (e θ s).toReal :=
        (summable_term μ e θ).sum_le_tsum _ fun s _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg
    _ = μ θ := tsum_term μ e θ

theorem sum_partial_terms (μ : Θ → ℝ) (e : Experiment Θ) (n : ℕ) :
    ∑ θ, ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal = ∑ s ∈ Finset.range n, probOut μ e s := by
  unfold probOut; rw [Finset.sum_comm]

theorem remB_simplex {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    remB μ e n ∈ stdSimplex ℝ Θ := by
  unfold remB
  split_ifs with h
  · have hpos : 0 < 1 - ∑ s ∈ Finset.range n, probOut μ e s := by linarith
    refine ⟨fun θ => div_nonneg (by linarith [partial_term_le hμ e n θ]) hpos.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_partial_terms, hμ.2]
    exact div_self hpos.ne'
  · exact hμ

theorem sum_probOut_le {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s ≤ 1 := by
  rw [← tsum_probOut hμ e]
  exact (summable_probOut μ e).sum_le_tsum _ fun s _ => probOut_nonneg hμ e s

/-- the finite Jensen step with the remainder belief -/
theorem jensen_trunc {G : (Θ → ℝ) → ℝ} (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G)
    {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s) +
      (1 - ∑ s ∈ Finset.range n, probOut μ e s) * G (remB μ e n) ≤ G μ := by
  classical
  set m := ∑ s ∈ Finset.range n, probOut μ e s with hm
  have hm1 : m ≤ 1 := sum_probOut_le hμ e n
  -- weights on `Option ℕ`: `some s` for `s < n`, `none` for the remainder
  let w : Option ℕ → ℝ := fun o => match o with
    | some s => probOut μ e s
    | none => 1 - m
  let z : Option ℕ → Θ → ℝ := fun o => match o with
    | some s => if probOut μ e s = 0 then μ else postOf μ e s
    | none => remB μ e n
  let T : Finset (Option ℕ) := Finset.insertNone (Finset.range n)
  have hw0 : ∀ o ∈ T, 0 ≤ w o := by
    intro o _
    cases o with
    | none => show 0 ≤ 1 - m; linarith
    | some s => exact probOut_nonneg hμ e s
  have hw1 : ∑ o ∈ T, w o = 1 := by
    simp only [T, Finset.sum_insertNone, w]; rw [← hm]; ring
  have hz : ∀ o ∈ T, z o ∈ stdSimplex ℝ Θ := by
    intro o _
    cases o with
    | none => exact remB_simplex hμ e n
    | some s =>
      show (if probOut μ e s = 0 then μ else postOf μ e s) ∈ stdSimplex ℝ Θ
      split_ifs with h
      · exact hμ
      · exact postOf_simplex hμ h
  have hJ := hG.le_map_sum hw0 hw1 hz
  have hbar : ∑ o ∈ T, w o • z o = μ := by
    funext θ
    simp only [T, Finset.sum_insertNone, w, z, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hs : ∀ s ∈ Finset.range n, probOut μ e s *
        (if probOut μ e s = 0 then μ else postOf μ e s) θ = μ θ * (e θ s).toReal := by
      intro s _
      split_ifs with h
      · rw [h, zero_mul, term_eq_zero hμ h θ]
      · exact probOut_mul_postOf hμ e s θ
    rw [Finset.sum_congr rfl hs]
    unfold remB
    split_ifs with h
    · rw [← hm]
      have hpos : (1 - m) ≠ 0 := by rw [hm]; linarith
      field_simp
      ring
    · have hm' : m = 1 := le_antisymm hm1 (not_lt.1 h)
      rw [hm', sub_self, zero_mul, zero_add]
      -- all mass is in the first `n` outcomes
      have hrest : ∑ θ', (μ θ' - ∑ s ∈ Finset.range n, μ θ' * (e θ' s).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, sum_partial_terms, hμ.2, ← hm, hm', sub_self]
      have hnn : ∀ θ' ∈ Finset.univ, 0 ≤ μ θ' - ∑ s ∈ Finset.range n, μ θ' * (e θ' s).toReal :=
        fun θ' _ => by linarith [partial_term_le hμ e n θ']
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrest θ (Finset.mem_univ θ)
      linarith
  rw [hbar] at hJ
  refine le_trans (le_of_eq ?_) hJ
  simp only [T, Finset.sum_insertNone, w, z, smul_eq_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [h, zero_mul, zero_mul]
  · rfl

/-- **Jensen's inequality for an experiment and a bounded concave function.** -/
theorem concave_jensen {G : (Θ → ℝ) → ℝ} (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G) (C : ℝ)
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * G (postOf μ e s) ≤ G μ := by
  have hbd : ∀ s, |probOut μ e s * G (postOf μ e s)| ≤ C * probOut μ e s := by
    intro s
    rw [abs_mul, abs_of_nonneg (probOut_nonneg hμ e s), mul_comm]
    by_cases h : probOut μ e s = 0
    · rw [h]; simp
    · exact mul_le_mul_of_nonneg_right (hC _ (postOf_simplex hμ h)) (probOut_nonneg hμ e s)
  have hsum : Summable fun s => probOut μ e s * G (postOf μ e s) :=
    Summable.of_norm_bounded ((summable_probOut μ e).mul_left C) (fun s => by
      rw [Real.norm_eq_abs]; exact hbd s)
  have hlim : Tendsto (fun n => ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s))
      atTop (𝓝 (∑' s, probOut μ e s * G (postOf μ e s))) := hsum.hasSum.tendsto_sum_nat
  have hm : Tendsto (fun n => ∑ s ∈ Finset.range n, probOut μ e s) atTop (𝓝 1) := by
    rw [← tsum_probOut hμ e]; exact (summable_probOut μ e).hasSum.tendsto_sum_nat
  have hub : ∀ n, ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s) ≤
      G μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s) := by
    intro n
    have h1 := jensen_trunc hG hμ e n
    have h2 : -C ≤ G (remB μ e n) := (abs_le.1 (hC _ (remB_simplex hμ e n))).1
    have h3 : 0 ≤ 1 - ∑ s ∈ Finset.range n, probOut μ e s := by linarith [sum_probOut_le hμ e n]
    nlinarith
  have hlim2 : Tendsto (fun n => G μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s)) atTop
      (𝓝 (G μ + C * (1 - 1))) := tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub hm))
  have := le_of_tendsto_of_tendsto hlim hlim2 (Eventually.of_forall hub)
  simpa using this

end Infra

end SelectiveDisclosure


/-! The recommendation linear program: obedient joint distributions of states and
recommendations (an action, or `none` = "conceal", worth an outside value `v`). Its value
`lpVal v b = max { Σ J(θ,a) uˢ(a) + v Σ J(θ,none) }` over obedient joints with state marginal `b`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace LP

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

/-- obedience of the recommended actions -/
def Obedient (J : Θ → Option A → ℝ) : Prop :=
  ∀ a a' : A, 0 ≤ ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a')

/-- obedient joints with state marginal `b` -/
def jointSet (b : Θ → ℝ) : Set (Θ → Option A → ℝ) :=
  {J | (∀ θ o, 0 ≤ J θ o) ∧ (∀ θ, ∑ o, J θ o = b θ) ∧ Obedient E J}

/-- the value of a recommendation -/
def val (v : ℝ) : Option A → ℝ
  | some a => E.us a
  | none => v

/-- the objective -/
noncomputable def lpObj (v : ℝ) (J : Θ → Option A → ℝ) : ℝ := ∑ θ, ∑ o, J θ o * val E v o

/-- the value of the program -/
noncomputable def lpVal (v : ℝ) (b : Θ → ℝ) : ℝ := sSup (lpObj E v '' jointSet E b)

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem lpObj_add (v : ℝ) (J J' : Θ → Option A → ℝ) :
    lpObj E v (J + J') = lpObj E v J + lpObj E v J' := by
  unfold lpObj; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lpObj_smul (v c : ℝ) (J : Θ → Option A → ℝ) : lpObj E v (c • J) = c * lpObj E v J := by
  unfold lpObj; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; congr 1
  ext; ring

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem convex_jointSet (b : Θ → ℝ) : Convex ℝ (jointSet E b) := by
  intro J hJ J' hJ' c d hc hd hcd
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hJ.1 θ o)) (mul_nonneg hd (hJ'.1 θ o))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hJ.2.1 θ, hJ'.2.1 θ]
    rw [← add_mul, hcd, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hJ.2.2 a a'
    have h2 := hJ'.2.2 a a'
    have e1 : ∑ θ, c * J θ (some a) * (E.ur θ a - E.ur θ a') =
        c * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    have e2 : ∑ θ, d * J' θ (some a) * (E.ur θ a - E.ur θ a') =
        d * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
    exact add_nonneg (mul_nonneg hc h1) (mul_nonneg hd h2)

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

/-- an optimal joint exists -/
theorem exists_opt (v : ℝ) {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    ∃ J ∈ jointSet E b, lpObj E v J = lpVal E v b := by
  obtain ⟨J, hJ, hmax⟩ := (isCompact_jointSet E b).exists_isMaxOn ⟨_, concealJ_mem E hb⟩
    (continuous_lpObj E v).continuousOn
  refine ⟨J, hJ, le_antisymm (le_lpVal E hJ) (csSup_le ⟨_, _, concealJ_mem E hb, rfl⟩ ?_)⟩
  rintro _ ⟨J', hJ', rfl⟩
  exact hmax hJ'

theorem lpVal_concave (v : ℝ) : ConcaveOn ℝ (stdSimplex ℝ Θ) (lpVal E v) := by
  refine ⟨convex_stdSimplex ℝ Θ, fun b1 hb1 b2 hb2 c d hc hd hcd => ?_⟩
  obtain ⟨J1, hJ1, h1⟩ := exists_opt E v hb1.1
  obtain ⟨J2, hJ2, h2⟩ := exists_opt E v hb2.1
  have hmem : c • J1 + d • J2 ∈ jointSet E (c • b1 + d • b2) := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc (hJ1.1 θ o)) (mul_nonneg hd (hJ2.1 θ o))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hJ1.2.1 θ, hJ2.2.1 θ]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have e1 : ∑ θ, c * J1 θ (some a) * (E.ur θ a - E.ur θ a') =
          c * ∑ θ, J1 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      have e2 : ∑ θ, d * J2 θ (some a) * (E.ur θ a - E.ur θ a') =
          d * ∑ θ, J2 θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      rw [e1, e2]
      exact add_nonneg (mul_nonneg hc (hJ1.2.2 a a')) (mul_nonneg hd (hJ2.2.2 a a'))
  have := le_lpVal (v := v) E hmem
  rw [lpObj_add, lpObj_smul, lpObj_smul, h1, h2] at this
  simpa [smul_eq_mul] using this

/-- recommending a fixed best reply -/
theorem uBar_le_lpVal [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    E.uBar q ≤ lpVal E v q := by
  obtain ⟨a, ha, hu⟩ := uBar_mem E q
  let J : Θ → Option A → ℝ := fun θ o => if o = some a then q θ else 0
  have hJ : J ∈ jointSet E q := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a1 a' => ?_⟩
    · simp only [J]; split_ifs; exact hq.1 θ; exact le_refl _
    · simp [J]
    · simp only [J, Option.some.injEq]
      by_cases h : a1 = a
      · subst h
        simp only [if_true]
        have := ha a'
        unfold Environment.recvPayoff at this
        rw [← sub_nonneg, ← Finset.sum_sub_distrib] at this
        simpa [mul_sub] using this
      · simp [h]
  have hobj : lpObj E v J = E.us a := by
    unfold lpObj
    simp only [J]
    have : ∀ θ, ∑ o, (if o = some a then q θ else 0) * val E v o = q θ * E.us a := by
      intro θ
      rw [Finset.sum_eq_single (some a)]
      · simp [val]
      · intro o _ ho; simp [ho]
      · simp
    simp only [this, ← Finset.sum_mul, hq.2, one_mul]
  rw [← hu, ← hobj]
  exact le_lpVal E hJ

theorem v_le_lpVal (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) : v ≤ lpVal E v q := by
  have hobj : lpObj E v (concealJ q) = v := by
    unfold lpObj concealJ
    have : ∀ θ, ∑ o : Option A, (if o = none then q θ else 0) * val E v o = q θ * v := by
      intro θ
      rw [Finset.sum_eq_single none]
      · simp [val]
      · intro o _ ho; simp [ho]
      · simp
    simp only [this, ← Finset.sum_mul, hq.2, one_mul]
  calc v = lpObj E v (concealJ q) := hobj.symm
    _ ≤ lpVal E v q := le_lpVal E (concealJ_mem E hq.1)

/-- a sender-preferred best reply at the point mass -/
theorem exists_state_act [Nonempty A] (θ : Θ) :
    ∃ a ∈ E.Astar (Pi.single θ 1), E.us a = E.uState θ := uBar_mem E _

theorem recvPayoff_single (θ : Θ) (a : A) : E.recvPayoff (Pi.single θ 1) a = E.ur θ a := by
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- revealing the state and disclosing iff it beats `v` -/
theorem sum_max_le_lpVal [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    ∑ θ, q θ * max (E.uState θ) v ≤ lpVal E v q := by
  classical
  choose ac hac hus using exists_state_act E
  let J : Θ → Option A → ℝ := fun θ o =>
    if v ≤ E.uState θ then (if o = some (ac θ) then q θ else 0) else (if o = none then q θ else 0)
  have hJ : J ∈ jointSet E q := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J]; split_ifs <;> first | exact hq.1 θ | exact le_refl _
    · simp only [J]; split_ifs <;> simp
    · refine Finset.sum_nonneg fun θ _ => ?_
      by_cases h1 : v ≤ E.uState θ
      · by_cases h2 : a = ac θ
        · have hJa : J θ (some a) = q θ := by simp [J, h1, h2]
          have := hac θ a'
          rw [recvPayoff_single, recvPayoff_single] at this
          rw [hJa, h2]
          exact mul_nonneg (hq.1 θ) (by linarith)
        · have hJa : J θ (some a) = 0 := by simp [J, h1, h2]
          rw [hJa, zero_mul]
      · have hJa : J θ (some a) = 0 := by simp [J, h1]
        rw [hJa, zero_mul]
  have hobj : lpObj E v J = ∑ θ, q θ * max (E.uState θ) v := by
    unfold lpObj
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [J]
    split_ifs with h1
    · rw [Finset.sum_eq_single (some (ac θ))]
      · simp [val, hus θ, max_eq_left h1]
      · intro o _ ho; simp [ho]
      · simp
    · rw [Finset.sum_eq_single none]
      · simp [val, max_eq_right (le_of_lt (not_le.1 h1))]
      · intro o _ ho; simp [ho]
      · simp
  rw [← hobj]
  exact le_lpVal E hJ

/-- at a point mass the program is worth `max(u(θ), v)` -/
theorem lpVal_single_le [Nonempty A] (v : ℝ) (θ : Θ) :
    lpVal E v (Pi.single θ 1) ≤ max (E.uState θ) v := by
  refine csSup_le ⟨_, _, concealJ_mem E (fun θ' => by
    by_cases h : θ' = θ <;> simp [Pi.single_apply, h]), rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hrow : ∀ θ', θ' ≠ θ → ∀ o, J θ' o = 0 := by
    intro θ' h o
    have := jointSet_bound E hJ θ' o
    simp only [Pi.single_apply, h, if_false] at this
    exact le_antisymm this (hJ.1 θ' o)
  unfold lpObj
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)]
  have hsum : ∑ o, J θ o = 1 := by rw [hJ.2.1 θ]; simp
  calc ∑ o, J θ o * val E v o ≤ ∑ o, J θ o * max (E.uState θ) v := by
        refine Finset.sum_le_sum fun o _ => ?_
        cases o with
        | none => exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hJ.1 θ none)
        | some a =>
          by_cases hz : J θ (some a) = 0
          · rw [hz, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ (some a))
            have hpos : 0 < J θ (some a) := lt_of_le_of_ne (hJ.1 θ (some a)) (Ne.symm hz)
            have hA : a ∈ E.Astar (Pi.single θ 1) := by
              intro a'
              have hob := hJ.2.2 a a'
              rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hrow θ' h]) (by simp)] at hob
              rw [recvPayoff_single, recvPayoff_single]
              have := (mul_nonneg_iff_of_pos_left hpos).1 hob
              linarith
            exact (us_le_uBar E hA).trans (le_max_left _ _)
    _ = max (E.uState θ) v := by rw [← Finset.sum_mul, hsum, one_mul]

theorem lpVal_le_bound [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    lpVal E v q ≤ usBound E + |v| := by
  refine csSup_le ⟨_, _, concealJ_mem E hq.1, rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hval : ∀ o, val E v o ≤ usBound E + |v| := by
    intro o
    cases o with
    | none => show v ≤ _; linarith [le_abs_self v, abs_nonneg (E.us (Classical.arbitrary A)),
        show 0 ≤ usBound E from Finset.sum_nonneg fun a _ => abs_nonneg _]
    | some a => show E.us a ≤ _; linarith [le_abs_self (E.us a), abs_us_le E a, abs_nonneg v]
  unfold lpObj
  calc ∑ θ, ∑ o, J θ o * val E v o ≤ ∑ θ, ∑ o, J θ o * (usBound E + |v|) :=
        Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (hval o) (hJ.1 θ o)
    _ = usBound E + |v| := by
        simp only [← Finset.sum_mul, hJ.2.1, hq.2, one_mul]

theorem abs_lpVal_le [Nonempty A] (v : ℝ) {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    |lpVal E v q| ≤ usBound E + |v| := by
  rw [abs_le]
  refine ⟨?_, lpVal_le_bound E v hq⟩
  have h1 := v_le_lpVal E v hq
  have h2 : 0 ≤ usBound E := Finset.sum_nonneg fun a _ => abs_nonneg _
  linarith [neg_abs_le v]

/-- **Jensen's inequality for the program value.** -/
theorem lpVal_jensen [Nonempty A] (v : ℝ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * lpVal E v (postOf μ e s) ≤ lpVal E v μ :=
  concave_jensen (lpVal_concave E v) _ (fun μ hμ => abs_lpVal_le E v hμ) hμ e

/-- the mass of a recommendation -/
def mass (J : Θ → Option A → ℝ) (o : Option A) : ℝ := ∑ θ, J θ o

/-- after an optimal recommendation the program is worth no more than the recommendation -/
theorem lpVal_post_le (v : ℝ) {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b)
    (hopt : lpObj E v J = lpVal E v b) {o : Option A} (ho : 0 < mass J o) :
    lpVal E v (fun θ => J θ o / mass J o) ≤ val E v o := by
  set P := mass J o with hP
  by_contra hcon
  push_neg at hcon
  have hne : (lpObj E v '' jointSet E (fun θ => J θ o / P)).Nonempty :=
    ⟨_, _, concealJ_mem E (fun θ => div_nonneg (hJ.1 θ o) ho.le), rfl⟩
  obtain ⟨_, ⟨J', hJ', rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hcon
  let J'' : Θ → Option A → ℝ := fun θ o' => J θ o' - (if o' = o then J θ o else 0) + P * J' θ o'
  have hmem : J'' ∈ jointSet E b := by
    refine ⟨fun θ o' => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J'']
      have := mul_nonneg ho.le (hJ'.1 θ o')
      split_ifs with h
      · subst h; linarith
      · linarith [hJ.1 θ o']
    · simp only [J'', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hJ'.2.1 θ,
        hJ.2.1 θ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
      ring
    · have h1 := hJ.2.2 a a'
      have h2 := hJ'.2.2 a a'
      simp only [J'', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have e2 : ∑ θ, P * J' θ (some a) * (E.ur θ a - E.ur θ a') =
          P * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; congr 1; ext; ring
      rw [e2]
      by_cases hao : some a = o
      · have hz : ∀ θ, (J θ (some a) - (if some a = o then J θ o else 0)) = 0 := by
          intro θ; rw [if_pos hao, hao, sub_self]
        have : ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') -
            ∑ θ, (if some a = o then J θ o else 0) * (E.ur θ a - E.ur θ a') = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun θ _ => ?_
          rw [← sub_mul, hz θ, zero_mul]
        rw [this, zero_add]
        exact mul_nonneg ho.le h2
      · simp only [hao, if_false, zero_mul, Finset.sum_const_zero, sub_zero]
        exact add_nonneg h1 (mul_nonneg ho.le h2)
  have hobj : lpObj E v J'' = lpObj E v J - P * val E v o + P * lpObj E v J' := by
    unfold lpObj
    simp only [J'', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ θ, ∑ o', (if o' = o then J θ o else 0) * val E v o' = P * val E v o := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hP, mass, Finset.sum_mul]
    have e2 : ∑ θ, ∑ o', P * J' θ o' * val E v o' = P * ∑ θ, ∑ o', J' θ o' * val E v o' := by
      rw [Finset.mul_sum]; congr 1; ext θ; rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
  have := le_lpVal (v := v) E hmem
  rw [hobj, hopt] at this
  nlinarith

end LP

end SelectiveDisclosure


/-! Berge-type semicontinuity: the supremum of a continuous function over the fibres of a closed
graph with compact range is upper semicontinuous; the value of the recommendation program is
continuous in the outside value and the belief. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace Berge

/-- **Berge (upper half).** -/
theorem usc_sSup_of_isClosed {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {G : Set (X × P)} (hG : IsClosed G) {K : Set P} (hK : IsCompact K)
    (hGK : ∀ z ∈ G, z.2 ∈ K) {f : X × P → ℝ} (hf : Continuous f) {S : Set X}
    (hne : ∀ x ∈ S, ∃ p, (x, p) ∈ G) :
    UpperSemicontinuousOn (fun x => sSup ((fun p => f (x, p)) '' {p | (x, p) ∈ G})) S := by
  have hfib : ∀ x, IsCompact {p | (x, p) ∈ G} := fun x =>
    hK.of_isClosed_subset (hG.preimage (continuous_const.prodMk continuous_id))
      (fun p hp => hGK _ hp)
  have hcont : ∀ x, ContinuousOn (fun p => f (x, p)) {p | (x, p) ∈ G} := fun x =>
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  intro x0 hx0 y hy
  have hP : ∀ p ∈ K, ∀ᶠ z : X × P in 𝓝 (x0, p), ((z.1, z.2) ∈ G → f (z.1, z.2) < y) := by
    intro p _
    by_cases hmem : (x0, p) ∈ G
    · have hlt : f (x0, p) < y :=
        lt_of_le_of_lt (le_csSup ((hfib x0).bddAbove_image (hcont x0)) ⟨p, hmem, rfl⟩) hy
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hlt)] with z hz _
      exact hz
    · filter_upwards [hG.isOpen_compl.mem_nhds hmem] with z hz hzG
      exact absurd hzG hz
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun x p => (x, p) ∈ G → f (x, p) < y) hP
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hxS
  obtain ⟨p0, hp0⟩ := hne x hxS
  exact ((hfib x).sSup_lt_iff_of_continuous ⟨p0, hp0⟩ (hcont x) y).2 fun p hp => hx p (hGK _ hp) hp

end Berge

namespace LP

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)

theorem lpObj_concealJ (v : ℝ) (c : Θ → ℝ) : lpObj E v (concealJ c) = ∑ θ, c θ * v := by
  unfold lpObj concealJ
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_option]
  simp [val]

theorem exists_pos_lb {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    ∃ β > 0, ∀ θ, 0 < b θ → β ≤ b θ := by
  classical
  let T := (Finset.univ.filter fun θ => 0 < b θ).image b
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ θ, b θ = 0 := Finset.sum_eq_zero fun θ _ =>
      le_antisymm (not_lt.1 (h (Finset.mem_univ θ))) (hb.1 θ)
    rw [hb.2] at this; exact one_ne_zero this
  refine ⟨T.min' hne, ?_, fun θ hθ => ?_⟩
  · obtain ⟨θ, hθ, heq⟩ := Finset.mem_image.1 (T.min'_mem hne)
    rw [← heq]
    exact (Finset.mem_filter.1 hθ).2
  · exact T.min'_le _ (Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hθ⟩))

/-- **Lower semicontinuity of the program value** (the feasible set is lower hemicontinuous: scale
an optimal joint down and conceal the remainder). -/
theorem lpVal_lsc :
    LowerSemicontinuousOn (fun q : ℝ × (Θ → ℝ) => lpVal E q.1 q.2)
      (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  intro q0 hq0 y hy
  have hb0 : q0.2 ∈ stdSimplex ℝ Θ := hq0.2
  obtain ⟨J, hJ, hJv⟩ := exists_opt E q0.1 hb0.1
  obtain ⟨β, hβ, hβle⟩ := exists_pos_lb hb0
  let s : (Θ → ℝ) → ℝ := fun b => 1 - ‖b - q0.2‖ / β
  let Φ : ℝ × (Θ → ℝ) → ℝ := fun q =>
    s q.2 * lpObj E q.1 J + ∑ θ, (q.2 θ - s q.2 * q0.2 θ) * q.1
  have hs0 : s q0.2 = 1 := by simp [s]
  have hΦ0 : Φ q0 = lpObj E q0.1 J := by
    simp only [Φ, hs0, one_mul, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
  have hscont : Continuous s := continuous_const.sub
    ((continuous_id.sub continuous_const).norm.div_const β)
  have hΦc : Continuous Φ := by
    have hlp : Continuous fun q : ℝ × (Θ → ℝ) => lpObj E q.1 J := by
      unfold lpObj
      refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
      refine continuous_const.mul ?_
      cases o with
      | none => exact continuous_fst
      | some a => exact continuous_const
    refine ((hscont.comp continuous_snd).mul hlp).add
      (continuous_finsetSum _ fun θ _ => ?_)
    exact (((continuous_apply θ).comp continuous_snd).sub
      ((hscont.comp continuous_snd).mul continuous_const)).mul continuous_fst
  have h1 : ∀ᶠ q in 𝓝 q0, y < Φ q :=
    hΦc.continuousAt.eventually (lt_mem_nhds (by rw [hΦ0, hJv]; exact hy))
  have h2 : ∀ᶠ q : ℝ × (Θ → ℝ) in 𝓝 q0, ‖q.2 - q0.2‖ < β := by
    have hc : Continuous fun q : ℝ × (Θ → ℝ) => ‖q.2 - q0.2‖ :=
      (continuous_snd.sub continuous_const).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hβ))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with q hq1 hq2 hqS
  have hbq : q.2 ∈ stdSimplex ℝ Θ := hqS.2
  set d := ‖q.2 - q0.2‖
  have hsq : s q.2 = 1 - d / β := rfl
  have hspos : 0 ≤ s q.2 := by
    rw [hsq]; have : d / β < 1 := (div_lt_one hβ).2 hq2; linarith
  have hcoord : ∀ θ, |q.2 θ - q0.2 θ| ≤ d := fun θ => by
    have := norm_le_pi_norm (q.2 - q0.2) θ
    simpa [Real.norm_eq_abs] using this
  have hrem : ∀ θ, 0 ≤ q.2 θ - s q.2 * q0.2 θ := by
    intro θ
    by_cases h0 : q0.2 θ = 0
    · rw [h0, mul_zero, sub_zero]; exact hbq.1 θ
    · have hpos : 0 < q0.2 θ := lt_of_le_of_ne (hb0.1 θ) (Ne.symm h0)
      have hβθ := hβle θ hpos
      have hd0 : 0 ≤ d := norm_nonneg _
      have h3 : d ≤ d / β * q0.2 θ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
        exact mul_le_mul_of_nonneg_left hβθ hd0
      have h4 := hcoord θ
      rw [abs_le] at h4
      rw [hsq]; nlinarith
  let J' : Θ → Option A → ℝ := s q.2 • J + concealJ (fun θ => q.2 θ - s q.2 * q0.2 θ)
  have hJ' : J' ∈ jointSet E q.2 := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, concealJ]
      refine add_nonneg (mul_nonneg hspos (hJ.1 θ o)) ?_
      split_ifs
      · exact hrem θ
      · exact le_refl _
    · simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hJ.2.1 θ]
      simp [concealJ]
    · have h := hJ.2.2 a a'
      simp only [J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, concealJ, reduceCtorEq,
        if_false, add_zero]
      have e : ∑ θ, s q.2 * J θ (some a) * (E.ur θ a - E.ur θ a') =
          s q.2 * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => by ring
      rw [e]; exact mul_nonneg hspos h
  have hval : lpObj E q.1 J' = Φ q := by
    simp only [J', lpObj_add, lpObj_smul, lpObj_concealJ, Φ]
  calc y < Φ q := hq1
    _ = lpObj E q.1 J' := hval.symm
    _ ≤ lpVal E q.1 q.2 := le_lpVal E hJ'

/-- **Continuity of the program value** on `ℝ × Δ(Θ)`. -/
theorem lpVal_continuousOn :
    ContinuousOn (fun q : ℝ × (Θ → ℝ) => lpVal E q.1 q.2) (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨lpVal_lsc E, ?_⟩
  let G : Set ((ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ)) :=
    {z | z.1.2 ∈ stdSimplex ℝ Θ ∧ z.2 ∈ jointSet E z.1.2}
  let K : Set (Θ → Option A → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1
  have hG : IsClosed G := by
    have e : G = {z | (∀ θ, 0 ≤ z.1.2 θ) ∧ ∑ θ, z.1.2 θ = 1} ∩
        ({z | ∀ θ o, 0 ≤ z.2 θ o} ∩ ({z | ∀ θ, ∑ o, z.2 θ o = z.1.2 θ} ∩
          {z | ∀ a a', 0 ≤ ∑ θ, z.2 θ (some a) * (E.ur θ a - E.ur θ a')})) := by
      ext z; simp only [G, Set.mem_setOf_eq, Set.mem_inter_iff, stdSimplex, jointSet, Obedient]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · rw [Set.setOf_and, Set.setOf_forall]
      exact (isClosed_iInter fun θ => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.1.2 θ by fun_prop)).inter
        (isClosed_eq (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ θ, z.1.2 θ by fun_prop) continuous_const)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_iInter fun o => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.2 θ o by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_eq
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ o, z.2 θ o by fun_prop)
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.1.2 θ by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
        (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => ∑ θ, z.2 θ (some a) * (E.ur θ a - E.ur θ a') by fun_prop)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hGK : ∀ z ∈ G, z.2 ∈ K := by
    intro z hz θ _ o _
    refine ⟨hz.2.1 θ o, (jointSet_bound E hz.2 θ o).trans ?_⟩
    exact (Finset.single_le_sum (fun θ' _ => hz.1.1 θ') (Finset.mem_univ θ)).trans_eq hz.1.2
  have hf : Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => lpObj E z.1.1 z.2 := by
    unfold lpObj
    refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
    refine (show Continuous fun z : (ℝ × (Θ → ℝ)) × (Θ → Option A → ℝ) => z.2 θ o by fun_prop).mul ?_
    cases o with
    | none => exact continuous_fst.comp continuous_fst
    | some a => exact continuous_const
  have h := Berge.usc_sSup_of_isClosed hG hK hGK hf (S := Set.univ ×ˢ stdSimplex ℝ Θ)
    (fun q hq => ⟨concealJ q.2, hq.2, concealJ_mem E hq.2.1⟩)
  have heq : ∀ q ∈ Set.univ ×ˢ stdSimplex ℝ Θ, lpVal E q.1 q.2 =
      sSup ((fun J => lpObj E (q, J).1.1 (q, J).2) '' {J | (q, J) ∈ G}) := by
    intro q hq
    unfold lpVal
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_setOf_eq, G]
    exact ⟨fun ⟨J, hJ, h⟩ => ⟨J, ⟨hq.2, hJ⟩, h⟩, fun ⟨J, hJ, h⟩ => ⟨J, hJ.2, h⟩⟩
  intro q hq y hy
  have hy' := hy
  simp only at hy'
  rw [heq q hq] at hy'
  filter_upwards [h q hq y hy', self_mem_nhdsWithin] with q' hq' hq'S
  show lpVal E q'.1 q'.2 < y
  rw [heq q' hq'S]; exact hq'

end LP

end SelectiveDisclosure


/-! The concavification of a bounded upper semicontinuous function on the simplex is attained by a
finite split (Carathéodory + compactness), and it dominates every experiment (countable Jensen). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace SelectiveDisclosure

namespace CavW

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem usc_mul_nonneg {α : Type*} [TopologicalSpace α] {s : Set α} {x : α} {f g : α → ℝ}
    (hf : ContinuousWithinAt f s x) (hg : UpperSemicontinuousWithinAt g s x)
    (hf0 : ∀ y ∈ s, 0 ≤ f y) (hg0 : ∀ y ∈ s, 0 ≤ g y) (hx : x ∈ s) :
    UpperSemicontinuousWithinAt (fun y => f y * g y) s x := by
  intro y hy
  have ha := hf0 x hx
  have hb := hg0 x hx
  set a := f x
  set b := g x
  set d := min 1 ((y - a * b) / (2 * (a + b + 1))) with hd
  have hd0 : 0 < d := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ (y - a * b) / (2 * (a + b + 1)) := min_le_right _ _
  have hd3 : d * (2 * (a + b + 1)) ≤ y - a * b := by rwa [le_div_iff₀ (by linarith)] at hd2
  have h1 : ∀ᶠ z in 𝓝[s] x, f z < a + d := hf.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝[s] x, g z < b + d := hg _ (by linarith)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hz
  have hdd : d * d ≤ d * 1 := mul_le_mul_of_nonneg_left hd1 hd0.le
  calc f z * g z ≤ (a + d) * (b + d) := mul_le_mul hz1.le hz2.le (hg0 z hz) (by linarith)
    _ < y := by nlinarith

theorem usc_comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set α} {t : Set β}
    {W : β → ℝ} {φ : α → β} {x : α} (hW : UpperSemicontinuousWithinAt W t (φ x))
    (hφ : ContinuousWithinAt φ s x) (hst : Set.MapsTo φ s t) :
    UpperSemicontinuousWithinAt (fun z => W (φ z)) s x := fun y hy =>
  (hφ.tendsto_nhdsWithin hst).eventually (hW y hy)

/-- `K`-point splits of `μ`: weights in the simplex, points in the simplex, mean `μ`. -/
def splitSet (K : ℕ) (μ : Θ → ℝ) : Set ((Fin K → ℝ) × (Fin K → Θ → ℝ)) :=
  (stdSimplex ℝ (Fin K) ×ˢ Set.pi Set.univ (fun _ => stdSimplex ℝ Θ)) ∩
    {x | ∀ θ, ∑ i, x.1 i * x.2 i θ = μ θ}

theorem isCompact_splitSet (K : ℕ) (μ : Θ → ℝ) : IsCompact (splitSet K μ) := by
  refine IsCompact.inter_right ((isCompact_stdSimplex ℝ (Fin K)).prod
    (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ Θ)) ?_
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun θ => isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((continuous_apply θ).comp ((continuous_apply i).comp continuous_snd))

/-- the split value -/
noncomputable def F (W : (Θ → ℝ) → ℝ) {K : ℕ} (x : (Fin K → ℝ) × (Fin K → Θ → ℝ)) : ℝ :=
  ∑ i, x.1 i * W (x.2 i)

theorem usc_F {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) (K : ℕ) (μ : Θ → ℝ) :
    UpperSemicontinuousOn (F W (K := K)) (splitSet K μ) := by
  intro x hx
  have hmaps : ∀ i, Set.MapsTo (fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) => z.2 i) (splitSet K μ)
      (stdSimplex ℝ Θ) := fun i z hz => hz.1.2 i (Set.mem_univ i)
  have hcont1 : ∀ i, Continuous fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) => z.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have hcont2 : ∀ i, Continuous fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) => z.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  have hterm : ∀ i, UpperSemicontinuousWithinAt
      (fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) => z.1 i * (W (z.2 i) + C)) (splitSet K μ) x := by
    intro i
    refine usc_mul_nonneg (hcont1 i).continuousWithinAt ?_ (fun z hz => hz.1.1.1 i) ?_ hx
    · refine UpperSemicontinuousWithinAt.add ?_ continuousWithinAt_const.upperSemicontinuousWithinAt
      exact usc_comp (hW _ (hmaps i hx)) (hcont2 i).continuousWithinAt (hmaps i)
    · intro z hz
      have := hC _ (hmaps i hz)
      linarith [neg_abs_le (W (z.2 i))]
  have hsum := upperSemicontinuousWithinAt_sum (a := Finset.univ) fun i _ => hterm i
  have hlin : ContinuousWithinAt
      (fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) => -(C * ∑ i, z.1 i)) (splitSet K μ) x :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => hcont1 i)).neg.continuousWithinAt
  have h := hsum.add hlin.upperSemicontinuousWithinAt
  have heq : (fun z : (Fin K → ℝ) × (Fin K → Θ → ℝ) =>
      ∑ i, z.1 i * (W (z.2 i) + C) + -(C * ∑ i, z.1 i)) = F W := by
    funext z
    simp only [F, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq] at h
  exact h

theorem splitSet_nonempty {K : ℕ} (hK : 0 < K) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    (splitSet K μ).Nonempty := by
  let i0 : Fin K := ⟨0, hK⟩
  refine ⟨(fun i => if i = i0 then 1 else 0, fun _ => μ), ⟨⟨⟨fun i => ?_, ?_⟩, fun i _ => hμ⟩, ?_⟩⟩
  · show 0 ≤ (if i = i0 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · show ∑ i, (if i = i0 then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq']; simp
  · intro θ
    show ∑ i, (if i = i0 then (1 : ℝ) else 0) * μ θ = μ θ
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp

theorem abs_F_le {W : (Θ → ℝ) → ℝ} {C : ℝ} (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {K : ℕ}
    {μ : Θ → ℝ} {x : (Fin K → ℝ) × (Fin K → Θ → ℝ)} (hx : x ∈ splitSet K μ) : |F W x| ≤ C := by
  unfold F
  calc |∑ i, x.1 i * W (x.2 i)| ≤ ∑ i, |x.1 i * W (x.2 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, x.1 i * C := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hx.1.1.1 i)]
        exact mul_le_mul_of_nonneg_left (hC _ (hx.1.2 i (Set.mem_univ i))) (hx.1.1.1 i)
    _ = C := by rw [← Finset.sum_mul, hx.1.1.2, one_mul]

/-- **Carathéodory step**: every finite split of `μ` has the value of some `(card Θ + 2)`-point
split. -/
theorem caratheodory_split (W : (Θ → ℝ) → ℝ) {μ : Θ → ℝ} {ι : Type*} [Fintype ι]
    (w' : ι → ℝ) (b' : ι → Θ → ℝ) (hw0 : ∀ i, 0 ≤ w' i) (hw1 : ∑ i, w' i = 1)
    (hb : ∀ i, b' i ∈ stdSimplex ℝ Θ) (hmean : ∀ θ, ∑ i, w' i * b' i θ = μ θ)
    (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ x ∈ splitSet (Fintype.card Θ + 2) μ, F W x = ∑ i, w' i * W (b' i) := by
  classical
  set K := Fintype.card Θ + 2
  let Gr : Set ((Θ → ℝ) × ℝ) := (fun b => (b, W b)) '' stdSimplex ℝ Θ
  let P : (Θ → ℝ) × ℝ := ∑ i, w' i • (b' i, W (b' i))
  have hP : P ∈ convexHull ℝ Gr :=
    (convex_convexHull ℝ Gr).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ Gr ⟨b' i, hb i, rfl⟩)
  obtain ⟨ι2, _, z, w2, hzr, hai, hw2, hw2s, hzP⟩ := eq_pos_convex_span_of_mem_convexHull hP
  have hcard : Fintype.card ι2 ≤ K := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (R := ℝ) (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h2
    omega
  let e : ι2 ↪ Fin K := (Fintype.equivFin ι2).toEmbedding.trans (Fin.castLEEmb hcard)
  have hz : ∀ i, z i ∈ Gr := fun i => hzr ⟨i, rfl⟩
  choose zb hzb hzeq using hz
  let wx : Fin K → ℝ := Function.extend e w2 0
  let bx : Fin K → Θ → ℝ := Function.extend e zb (fun _ => μ)
  have hwx : ∀ i, wx (e i) = w2 i := fun i => e.injective.extend_apply _ _ _
  have hbx : ∀ i, bx (e i) = zb i := fun i => e.injective.extend_apply _ _ _
  have hwx0 : ∀ j, (¬∃ i, e i = j) → wx j = 0 := fun j hj => by
    simp only [wx]; rw [Function.extend_apply' _ _ _ hj]; rfl
  have hbx0 : ∀ j, (¬∃ i, e i = j) → bx j = μ := fun j hj => by
    simp only [bx]; rw [Function.extend_apply' _ _ _ hj]
  -- sums over `Fin K` of functions vanishing off the range of `e`
  have hsumE : ∀ g : Fin K → ℝ, (∀ j, (¬∃ i, e i = j) → g j = 0) →
      ∑ j, g j = ∑ i, g (e i) := by
    intro g hg
    rw [← Finset.sum_map Finset.univ e g]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
    rintro ⟨i, rfl⟩
    exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))
  have hP1 : ∀ θ, ∑ i, w2 i * zb i θ = μ θ := by
    intro θ
    have h := congrArg (fun q : (Θ → ℝ) × ℝ => q.1 θ) hzP
    simp only [P, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← hmean θ, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hzeq i]
  have hP2 : ∑ i, w2 i * W (zb i) = ∑ i, w' i * W (b' i) := by
    have h := congrArg (fun q : (Θ → ℝ) × ℝ => q.2) hzP
    simp only [P, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hzeq i]
  refine ⟨(wx, bx), ⟨⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, fun θ => ?_⟩, ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj; show 0 ≤ wx (e i); rw [hwx]; exact (hw2 i).le
    · show 0 ≤ wx j; rw [hwx0 j hj]
  · show ∑ j, wx j = 1
    rw [hsumE wx hwx0]; simp_rw [hwx]; exact hw2s
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj; show bx (e i) ∈ _; rw [hbx]; exact hzb i
    · show bx j ∈ _; rw [hbx0 j hj]; exact hμ
  · show ∑ j, wx j * bx j θ = μ θ
    rw [hsumE (fun j => wx j * bx j θ) fun j hj => by show wx j * bx j θ = 0; rw [hwx0 j hj, zero_mul]]
    simp_rw [hwx, hbx]; exact hP1 θ
  · show ∑ j, wx j * W (bx j) = _
    rw [hsumE (fun j => wx j * W (bx j)) fun j hj => by show wx j * W (bx j) = 0; rw [hwx0 j hj, zero_mul]]
    simp_rw [hwx, hbx]; exact hP2

theorem exists_max {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ x ∈ splitSet (Fintype.card Θ + 2) μ, IsMaxOn (F W) (splitSet (Fintype.card Θ + 2) μ) x :=
  (usc_F hW hC _ μ).exists_isMaxOn (splitSet_nonempty (by omega) hμ) (isCompact_splitSet _ μ)

/-- the concavification (over `(card Θ + 2)`-point splits) -/
noncomputable def Cv (W : (Θ → ℝ) → ℝ) (μ : Θ → ℝ) : ℝ :=
  sSup (F W '' splitSet (Fintype.card Θ + 2) μ)

theorem Cv_eq {W : (Θ → ℝ) → ℝ} {μ : Θ → ℝ} {x} (hx : x ∈ splitSet (Fintype.card Θ + 2) μ)
    (hmax : IsMaxOn (F W) (splitSet (Fintype.card Θ + 2) μ) x) : Cv W μ = F W x :=
  IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩

theorem split_le_Cv {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    {ι : Type*} [Fintype ι] (w' : ι → ℝ) (b' : ι → Θ → ℝ) (hw0 : ∀ i, 0 ≤ w' i)
    (hw1 : ∑ i, w' i = 1) (hb : ∀ i, b' i ∈ stdSimplex ℝ Θ)
    (hmean : ∀ θ, ∑ i, w' i * b' i θ = μ θ) : ∑ i, w' i * W (b' i) ≤ Cv W μ := by
  obtain ⟨x, hx, hmax⟩ := exists_max hW hC hμ
  obtain ⟨y, hy, hyv⟩ := caratheodory_split W w' b' hw0 hw1 hb hmean hμ
  rw [Cv_eq hx hmax, ← hyv]
  exact hmax hy

theorem abs_Cv_le {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    |Cv W μ| ≤ C := by
  obtain ⟨x, hx, hmax⟩ := exists_max hW hC hμ
  rw [Cv_eq hx hmax]; exact abs_F_le hC hx

theorem le_Cv {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    W μ ≤ Cv W μ := by
  have h := split_le_Cv hW hC hμ (ι := Unit) (fun _ => 1) (fun _ => μ) (fun _ => zero_le_one)
    (by simp) (fun _ => hμ) (fun θ => by simp)
  simpa using h

theorem concaveOn_Cv {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) : ConcaveOn ℝ (stdSimplex ℝ Θ) (Cv W) := by
  refine ⟨convex_stdSimplex ℝ Θ, fun μ1 hμ1 μ2 hμ2 a b ha hb hab => ?_⟩
  obtain ⟨x1, hx1, hmax1⟩ := exists_max hW hC hμ1
  obtain ⟨x2, hx2, hmax2⟩ := exists_max hW hC hμ2
  rw [Cv_eq hx1 hmax1, Cv_eq hx2 hmax2]
  have hmem : a • μ1 + b • μ2 ∈ stdSimplex ℝ Θ := convex_stdSimplex ℝ Θ hμ1 hμ2 ha hb hab
  let w' : Fin (Fintype.card Θ + 2) ⊕ Fin (Fintype.card Θ + 2) → ℝ :=
    Sum.elim (fun i => a * x1.1 i) (fun i => b * x2.1 i)
  let b' : Fin (Fintype.card Θ + 2) ⊕ Fin (Fintype.card Θ + 2) → Θ → ℝ := Sum.elim x1.2 x2.2
  have h := split_le_Cv hW hC hmem w' b'
    (fun i => by cases i with
      | inl i => exact mul_nonneg ha (hx1.1.1.1 i)
      | inr i => exact mul_nonneg hb (hx2.1.1.1 i))
    (by simp only [w', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
          hx1.1.1.2, hx2.1.1.2]; linarith)
    (fun i => by cases i with
      | inl i => exact hx1.1.2 i (Set.mem_univ i)
      | inr i => exact hx2.1.2 i (Set.mem_univ i))
    (fun θ => by
      simp only [w', b', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ← hx1.2 θ, ← hx2.2 θ, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring)
  simp only [w', b', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
  simp only [F, smul_eq_mul, Finset.mul_sum]
  calc ∑ i, a * (x1.1 i * W (x1.2 i)) + ∑ i, b * (x2.1 i * W (x2.2 i))
      = ∑ i, a * x1.1 i * W (x1.2 i) + ∑ i, b * x2.1 i * W (x2.2 i) := by
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := h

/-- **Concavification of a bounded usc function is attained by a finite split, and dominates every
experiment.** -/
theorem usc_cav_attained (W : (Θ → ℝ) → ℝ) (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ))
    (C : ℝ) (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (b : Fin k → Θ → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, b i ∈ stdSimplex ℝ Θ) ∧
      (∀ θ, ∑ i, w i * b i θ = μ θ) ∧
      (∀ (ι : Type*) [Fintype ι] (w' : ι → ℝ) (b' : ι → Θ → ℝ), (∀ i, 0 ≤ w' i) →
        ∑ i, w' i = 1 → (∀ i, b' i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w' i * b' i θ = μ θ) →
        ∑ i, w' i * W (b' i) ≤ ∑ i, w i * W (b i)) ∧
      (∀ e : Experiment Θ,
        ∑' s, (∑ θ, μ θ * (e θ s).toReal) * W (postOf μ e s) ≤ ∑ i, w i * W (b i)) := by
  obtain ⟨x, hx, hmax⟩ := exists_max hW hC hμ
  have hCv : Cv W μ = ∑ i, x.1 i * W (x.2 i) := Cv_eq hx hmax
  refine ⟨_, x.1, x.2, hx.1.1.1, hx.1.1.2, fun i => hx.1.2 i (Set.mem_univ i), hx.2,
    fun ι _ w' b' hw0 hw1 hb hmean => ?_, fun e => ?_⟩
  · rw [← hCv]; exact split_le_Cv hW hC hμ w' b' hw0 hw1 hb hmean
  · rw [← hCv]
    have hCv0 : 0 ≤ C := le_trans (abs_nonneg _) (hC μ hμ)
    have hJ := Infra.concave_jensen (concaveOn_Cv hW hC) C (fun ν hν => abs_Cv_le hW hC hν) hμ e
    refine le_trans ?_ hJ
    have hbd : ∀ (G : (Θ → ℝ) → ℝ), (∀ ν ∈ stdSimplex ℝ Θ, |G ν| ≤ C) →
        Summable fun s => Infra.probOut μ e s * G (postOf μ e s) := by
      intro G hG
      refine Summable.of_norm_bounded ((Infra.summable_probOut μ e).mul_left C) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Infra.probOut_nonneg hμ e s), mul_comm]
      by_cases h : Infra.probOut μ e s = 0
      · rw [h]; simp
      · exact mul_le_mul_of_nonneg_right (hG _ (Infra.postOf_simplex hμ h))
          (Infra.probOut_nonneg hμ e s)
    refine (hbd W hC).tsum_le_tsum (fun s => ?_) (hbd (Cv W) fun ν hν => abs_Cv_le hW hC hν)
    by_cases h : Infra.probOut μ e s = 0
    · simp only [Infra.probOut] at h ⊢; rw [h]; simp
    · exact mul_le_mul_of_nonneg_left (le_Cv hW hC (Infra.postOf_simplex hμ h))
        (Infra.probOut_nonneg hμ e s)

end CavW

end SelectiveDisclosure


/-! **Margins at non-credible posteriors of the unique optimal experiment.** A one-pool split of a
posterior `π*` of `σ*` (a pool `m ≤ π*`, the rest revealed state by state) is worth at most
`ū(π*)`; if it reveals a non-credible state `θ₁` with weight bounded below, it is worth strictly
less (uniqueness of `σ*`). Both bounds persist, with a uniform margin, near `π*`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Marg

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the value of the one-pool split of `μ` with (unnormalized) pool `m` -/
noncomputable def poolVal (E : Environment Θ A) (μ m : Θ → ℝ) : ℝ :=
  (∑ θ, m θ) * E.uBar m + ∑ θ, (μ θ - m θ) * E.uState θ

theorem recvPayoff_smul (E : Environment Θ A) (c : ℝ) (m : Θ → ℝ) (a : A) :
    E.recvPayoff (c • m) a = c * E.recvPayoff m a := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem astar_smul (E : Environment Θ A) {c : ℝ} (hc : 0 < c) (m : Θ → ℝ) :
    E.Astar (c • m) = E.Astar m := by
  ext a
  simp only [Environment.Astar, Set.mem_setOf_eq, recvPayoff_smul]
  exact forall_congr' fun a' => mul_le_mul_iff_of_pos_left hc

theorem uBar_smul (E : Environment Θ A) {c : ℝ} (hc : 0 < c) (m : Θ → ℝ) :
    E.uBar (c • m) = E.uBar m := by
  unfold Environment.uBar; rw [astar_smul E hc]

theorem isClosed_astar' (E : Environment Θ A) (a : A) :
    IsClosed {π : Θ → ℝ | a ∈ E.Astar π} := by
  have : {π : Θ → ℝ | a ∈ E.Astar π} =
      ⋂ a', {π : Θ → ℝ | E.recvPayoff π a' ≤ E.recvPayoff π a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  refine isClosed_iInter fun a' => isClosed_le ?_ ?_ <;>
  · unfold Environment.recvPayoff
    exact continuous_finsetSum _ fun θ _ => (continuous_apply θ).mul continuous_const

theorem usc_uBar [Nonempty A] (E : Environment Θ A) : UpperSemicontinuous E.uBar := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  have : E.uBar ⁻¹' Set.Ici c =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_preimage, Set.mem_Ici, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar' E a

/-- `poolVal` is upper semicontinuous on pairs with a nonnegative pool -/
theorem usc_poolVal [Nonempty A] (E : Environment Θ A) {S : Set ((Θ → ℝ) × (Θ → ℝ))}
    (hS : ∀ z ∈ S, ∀ θ, 0 ≤ z.2 θ) :
    UpperSemicontinuousOn (fun z : (Θ → ℝ) × (Θ → ℝ) => poolVal E z.1 z.2) S := by
  intro z hz
  set C := usBound E
  have hsum : Continuous fun z : (Θ → ℝ) × (Θ → ℝ) => ∑ θ, z.2 θ :=
    continuous_finsetSum _ fun θ _ => (continuous_apply θ).comp continuous_snd
  have h1 : UpperSemicontinuousWithinAt
      (fun z : (Θ → ℝ) × (Θ → ℝ) => (∑ θ, z.2 θ) * (E.uBar z.2 + C)) S z := by
    refine CavW.usc_mul_nonneg hsum.continuousWithinAt ?_
      (fun y hy => Finset.sum_nonneg fun θ _ => hS y hy θ) (fun y _ => ?_) hz
    · refine UpperSemicontinuousWithinAt.add ?_
        continuousWithinAt_const.upperSemicontinuousWithinAt
      exact CavW.usc_comp (t := Set.univ) (UpperSemicontinuousAt.upperSemicontinuousWithinAt (s := Set.univ) ((usc_uBar E) z.2))
        continuous_snd.continuousWithinAt (fun _ _ => Set.mem_univ _)
    · have := abs_uBar_le E y.2
      linarith [neg_abs_le (E.uBar y.2)]
  have h2 : ContinuousWithinAt (fun z : (Θ → ℝ) × (Θ → ℝ) =>
      -(C * ∑ θ, z.2 θ) + ∑ θ, (z.1 θ - z.2 θ) * E.uState θ) S z := by
    refine ((continuous_const.mul hsum).neg.add (continuous_finsetSum _ fun θ _ => ?_)).continuousWithinAt
    exact (((continuous_apply θ).comp continuous_fst).sub
      ((continuous_apply θ).comp continuous_snd)).mul continuous_const
  have h := h1.add h2.upperSemicontinuousWithinAt
  have heq : (fun z : (Θ → ℝ) × (Θ → ℝ) => (∑ θ, z.2 θ) * (E.uBar z.2 + C) +
      (-(C * ∑ θ, z.2 θ) + ∑ θ, (z.1 θ - z.2 θ) * E.uState θ)) =
      fun z => poolVal E z.1 z.2 := by
    funext z; unfold poolVal; ring
  rw [heq] at h
  exact h

/-- **Berge (upper half), upper semicontinuous objective.** -/
theorem usc_sSup_of_isClosed' {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {G : Set (X × P)} (hG : IsClosed G) {K : Set P} (hK : IsCompact K)
    (hGK : ∀ z ∈ G, z.2 ∈ K) {f : X × P → ℝ} (hf : UpperSemicontinuousOn f G) {S : Set X}
    (hne : ∀ x ∈ S, ∃ p, (x, p) ∈ G) :
    UpperSemicontinuousOn (fun x => sSup ((fun p => f (x, p)) '' {p | (x, p) ∈ G})) S := by
  have hfib : ∀ x, IsCompact {p | (x, p) ∈ G} := fun x =>
    hK.of_isClosed_subset (hG.preimage (continuous_const.prodMk continuous_id))
      (fun p hp => hGK _ hp)
  have hcont : ∀ x, UpperSemicontinuousOn (fun p => f (x, p)) {p | (x, p) ∈ G} := fun x p hp =>
    CavW.usc_comp (hf _ hp) (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun q hq => hq)
  intro x0 hx0 y hy
  have hbdd : ∀ x, BddAbove ((fun p => f (x, p)) '' {p | (x, p) ∈ G}) := fun x =>
    (hcont x).bddAbove_of_isCompact (hfib x)
  have hP : ∀ p ∈ K, ∀ᶠ z : X × P in 𝓝 (x0, p), ((z.1, z.2) ∈ G → f (z.1, z.2) < y) := by
    intro p _
    by_cases hmem : (x0, p) ∈ G
    · have hlt : f (x0, p) < y := lt_of_le_of_lt (le_csSup (hbdd x0) ⟨p, hmem, rfl⟩) hy
      have := hf _ hmem y hlt
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [this] with z hz hzG
      exact hz hzG
    · filter_upwards [hG.isOpen_compl.mem_nhds hmem] with z hz hzG
      exact absurd hzG hz
  have h := hK.eventually_forall_of_forall_eventually
    (P := fun x p => (x, p) ∈ G → f (x, p) < y) hP
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hxS
  obtain ⟨p0, hp0⟩ := hne x hxS
  obtain ⟨pm, hpm, hmax⟩ := (hcont x).exists_isMaxOn ⟨p0, hp0⟩ (hfib x)
  have hge : IsGreatest ((fun p => f (x, p)) '' {p | (x, p) ∈ G}) (f (x, pm)) :=
    ⟨⟨pm, hpm, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmax hp⟩
  rw [hge.csSup_eq]
  exact hx pm (hGK _ hpm) hpm

end Marg

end SelectiveDisclosure

namespace SelectiveDisclosure

namespace Marg

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

section Split

variable (E : Environment Θ A) [Nonempty A] (q : PMF A) (b : A → Belief Θ) (πs : Belief Θ)

/-- the point mass as a belief -/
noncomputable def dl (θ : Θ) : Belief Θ :=
  ⟨Pi.single θ 1, fun θ' => by by_cases h : θ' = θ <;> simp [Pi.single_apply, h],
    by simp⟩

open Classical in
/-- the normalized pool (any belief if the pool is empty) -/
noncomputable def poolB (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) : Belief Θ :=
  if h : 0 < ∑ θ, m θ then
    ⟨fun θ => m θ / ∑ θ, m θ, fun θ => div_nonneg (hm θ) h.le, by
      rw [← Finset.sum_div]; exact div_self h.ne'⟩
  else πs

theorem sum_mul_poolB (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) (θ : Θ) :
    (∑ θ, m θ) * (poolB πs m hm : Θ → ℝ) θ = m θ := by
  unfold poolB
  split_ifs with h
  · show (∑ θ, m θ) * (m θ / ∑ θ, m θ) = m θ
    field_simp
  · have h0 : ∑ θ, m θ = 0 := le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun θ _ => hm θ)
    rw [h0, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun θ _ => hm θ).1 h0 θ (Finset.mem_univ θ)).symm

theorem sum_mul_uBar_poolB (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) :
    (∑ θ, m θ) * E.uBar (poolB πs m hm : Θ → ℝ) = (∑ θ, m θ) * E.uBar m := by
  unfold poolB
  split_ifs with h
  · congr 1
    have : (fun θ => m θ / ∑ θ, m θ) = (∑ θ, m θ)⁻¹ • m := by
      funext θ; simp [div_eq_inv_mul]
    show E.uBar (fun θ => m θ / ∑ θ, m θ) = _
    rw [this, uBar_smul E (inv_pos.2 h)]
  · have h0 : ∑ θ, m θ = 0 := le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun θ _ => hm θ)
    rw [h0, zero_mul, zero_mul]

/-- the real mass of `π*` under `σ*` -/
noncomputable def wst : ℝ := ((q.map b) πs).toReal

theorem wst_eq : wst q b πs = ∑ a, if b a = πs then (q a).toReal else 0 := by
  unfold wst
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : b a = πs
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]; rfl

open Classical in
/-- the real weights of the modified split -/
noncomputable def wt (m : Θ → ℝ) : A ⊕ Option Θ → ℝ
  | Sum.inl a => if b a = πs then 0 else (q a).toReal
  | Sum.inr none => wst q b πs * ∑ θ, m θ
  | Sum.inr (some θ) => wst q b πs * ((πs : Θ → ℝ) θ - m θ)

/-- the points of the modified split -/
noncomputable def pts (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) : A ⊕ Option Θ → Belief Θ
  | Sum.inl a => b a
  | Sum.inr none => poolB πs m hm
  | Sum.inr (some θ) => dl θ

theorem wst_nonneg : 0 ≤ wst q b πs := ENNReal.toReal_nonneg

theorem wt_nonneg (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ) :
    ∀ i, 0 ≤ wt q b πs m i := by
  rintro (a | _ | θ)
  · simp only [wt]; split_ifs; exact le_refl _; exact ENNReal.toReal_nonneg
  · exact mul_nonneg (wst_nonneg q b πs) (Finset.sum_nonneg fun θ _ => hm θ)
  · exact mul_nonneg (wst_nonneg q b πs) (by linarith [hm1 θ])

/-- the key identity: expectations under the modified split -/
theorem sum_wt (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) (F : Belief Θ → ℝ) :
    ∑ i, wt q b πs m i * F (pts b πs m hm i) =
      ∑ a, (q a).toReal * F (b a) - wst q b πs * F πs +
        wst q b πs * ((∑ θ, m θ) * F (poolB πs m hm) +
          ∑ θ, ((πs : Θ → ℝ) θ - m θ) * F (dl θ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [wt, pts]
  have h1 : ∑ a, (q a).toReal * F (b a) =
      ∑ a, (if b a = πs then 0 else (q a).toReal) * F (b a) + wst q b πs * F πs := by
    rw [wst_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : b a = πs
    · simp [h]
    · simp [h]
  have h2 : ∑ θ, wst q b πs * ((πs : Θ → ℝ) θ - m θ) * F (dl θ) =
      ∑ θ, wst q b πs * (((πs : Θ → ℝ) θ - m θ) * F (dl θ)) :=
    Finset.sum_congr rfl fun θ _ => by ring
  rw [h1, h2, ← Finset.mul_sum]
  ring

theorem sum_wt_one (m : Θ → ℝ) (hm : ∀ θ, 0 ≤ m θ) : ∑ i, wt q b πs m i = 1 := by
  have h := sum_wt q b πs m hm (fun _ => 1)
  simp only [mul_one] at h
  rw [h, pmf_fintype_sum_toReal q]
  have : ∑ θ, m θ + ∑ θ, ((πs : Θ → ℝ) θ - m θ) = 1 := by
    have hs : ∑ θ, (πs : Θ → ℝ) θ = 1 := πs.2.2
    rw [Finset.sum_sub_distrib]; linarith
  rw [this]; ring

/-- the modified law of beliefs -/
noncomputable def modPMF (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ) :
    PMF (Belief Θ) :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (wt q b πs m i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => wt_nonneg q b πs m hm1 hm i), sum_wt_one q b πs m hm,
      ENNReal.ofReal_one])).map (pts b πs m hm)

theorem expect_modPMF (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ)
    {F : Belief Θ → ℝ} (hF : Bdd F) :
    expect (modPMF q b πs m hm1 hm) F =
      expect (q.map b) F - wst q b πs * F πs +
        wst q b πs * ((∑ θ, m θ) * F (poolB πs m hm) +
          ∑ θ, ((πs : Θ → ℝ) θ - m θ) * F (dl θ)) := by
  unfold modPMF
  rw [expect_map _ _ hF, expect_fintype, expect_map _ _ hF, expect_fintype]
  simp only [Function.comp_apply]
  rw [← sum_wt q b πs m hm F]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PMF.ofFintype_apply, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (wt_nonneg q b πs m hm1 hm i)]

theorem coord_bdd (θ : Θ) : Bdd fun π : Belief Θ => (π : Θ → ℝ) θ :=
  ⟨1, fun π => belief_coord_le π θ⟩

theorem modPMF_bp (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ) (θ : Θ) :
    expect (modPMF q b πs m hm1 hm) (fun π => (π : Θ → ℝ) θ) =
      expect (q.map b) (fun π => (π : Θ → ℝ) θ) := by
  rw [expect_modPMF q b πs m hm1 hm (coord_bdd θ), sum_mul_poolB]
  have : ∑ θ', ((πs : Θ → ℝ) θ' - m θ') * (dl θ' : Θ → ℝ) θ = (πs : Θ → ℝ) θ - m θ := by
    simp only [dl, Pi.single_apply]
    rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [this]; ring

theorem modPMF_uBar (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ) :
    expect (modPMF q b πs m hm1 hm) (fun π => E.uBar (π : Θ → ℝ)) =
      expect (q.map b) (fun π => E.uBar (π : Θ → ℝ)) - wst q b πs * E.uBar πs +
        wst q b πs * poolVal E πs m := by
  rw [expect_modPMF q b πs m hm1 hm ⟨_, fun π => abs_uBar_le E _⟩, sum_mul_uBar_poolB E πs m hm]
  rfl

end Split

end Marg

end SelectiveDisclosure

namespace SelectiveDisclosure

namespace Marg

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

section Opt

variable (E : Environment Θ A) [Nonempty A] {σstar : ProbabilityMeasure (Belief Θ)}

theorem finite_rep (hA2 : E.IsUniqueOptimal σstar) {πs : Belief Θ} (hπ : Induces σstar πs) :
    ∃ (q : PMF A) (b : A → Belief Θ), σstar = ofPMF (q.map b) ∧ 0 < wst q b πs ∧
      (∀ θ, expect (q.map b) (fun π => (π : Θ → ℝ) θ) = E.π0 θ) ∧
      expect (q.map b) (fun π => E.uBar (π : Θ → ℝ)) = E.Vbar := by
  obtain ⟨q, b, -, hσ⟩ := unique_optimal_finite E hA2
  refine ⟨q, b, hσ, ?_, fun θ => ?_, ?_⟩
  · rw [hσ, induces_ofPMF_iff] at hπ
    exact ENNReal.toReal_pos hπ (PMF.apply_ne_top _ _)
  · have h := hA2.1.1 θ
    rw [hσ] at h
    unfold ofPMF at h
    simp only [ProbabilityMeasure.coe_mk] at h
    rwa [integral_pmf _ (coord_bdd θ)] at h
  · have h := hA2.1.2
    rwa [hσ, expUBar_ofPMF] at h

/-- **Optimality bound**: a one-pool split of a posterior of `σ*` is worth at most `ū(π*)`. -/
theorem pool_le (hA2 : E.IsUniqueOptimal σstar) {πs : Belief Θ} (hπ : Induces σstar πs)
    (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ) :
    poolVal E πs m ≤ E.uBar πs := by
  obtain ⟨q, b, hσ, hw, hbp, hval⟩ := finite_rep E hA2 hπ
  have hbp' : E.BayesPlausible (ofPMF (modPMF q b πs m hm1 hm)) :=
    bayesPlausible_ofPMF E _ fun θ => by rw [modPMF_bp q b πs m hm1 hm θ, hbp θ]
  have h := le_Vbar E _ hbp'
  rw [expUBar_ofPMF, modPMF_uBar E q b πs m hm1 hm, hval] at h
  have : wst q b πs * (poolVal E πs m - E.uBar πs) ≤ 0 := by linarith
  have := (mul_nonpos_iff.1 this)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- **Strict loss** (uniqueness of `σ*`): a one-pool split of `π*` that reveals some of a
non-credible state `θ₁` is worth strictly less than `ū(π*)`. -/
theorem pool_lt (hA2 : E.IsUniqueOptimal σstar) {πs : Belief Θ} (hπ : Induces σstar πs)
    {θ1 : Θ} (hnc : E.uBar πs < E.uState θ1)
    (m : Θ → ℝ) (hm1 : ∀ θ, m θ ≤ (πs : Θ → ℝ) θ) (hm : ∀ θ, 0 ≤ m θ)
    (hc : m θ1 < (πs : Θ → ℝ) θ1) :
    poolVal E πs m < E.uBar πs := by
  classical
  obtain ⟨q, b, hσ, hw, hbp, hval⟩ := finite_rep E hA2 hπ
  by_contra hge
  push_neg at hge
  have hbp' : E.BayesPlausible (ofPMF (modPMF q b πs m hm1 hm)) :=
    bayesPlausible_ofPMF E _ fun θ => by rw [modPMF_bp q b πs m hm1 hm θ, hbp θ]
  have hle := le_Vbar E _ hbp'
  have heq : E.expUBar (ofPMF (modPMF q b πs m hm1 hm)) = E.Vbar := by
    refine le_antisymm hle ?_
    rw [expUBar_ofPMF, modPMF_uBar E q b πs m hm1 hm, hval]
    nlinarith
  have hsame := hA2.2 _ ⟨hbp', heq⟩
  rw [hσ] at hsame
  -- compare the mass at `π*`
  let F : Belief Θ → ℝ := fun π => if π = πs then 1 else 0
  have hF : Bdd F := ⟨1, fun π => by simp only [F]; split_ifs <;> simp⟩
  have hint := congrArg (fun σ : ProbabilityMeasure (Belief Θ) => ∫ π, F π ∂(σ : Measure (Belief Θ)))
    hsame
  simp only [ofPMF, ProbabilityMeasure.coe_mk] at hint
  rw [integral_pmf _ hF, integral_pmf _ hF, expect_modPMF q b πs m hm1 hm hF] at hint
  have hdl : ∀ θ, F (dl θ) = 0 := by
    intro θ
    simp only [F]
    rw [if_neg]
    intro he
    have hv : (Pi.single θ 1 : Θ → ℝ) = (πs : Θ → ℝ) := congrArg Subtype.val he
    by_cases hθ : θ = θ1
    · subst hθ
      have : E.uBar (πs : Θ → ℝ) = E.uState θ := by rw [← hv]; rfl
      linarith
    · have h1 := congrFun hv θ1
      simp only [Pi.single_apply, if_neg (Ne.symm hθ)] at h1
      linarith [hm θ1]
  have hFp : F πs = 1 := by simp [F]
  have hFb : F (poolB πs m hm) ≤ 1 := by simp only [F]; split_ifs <;> norm_num
  have hFb0 : 0 ≤ F (poolB πs m hm) := by simp only [F]; split_ifs <;> norm_num
  simp only [hdl, mul_zero, Finset.sum_const_zero, add_zero, hFp, mul_one] at hint
  have hsum : ∑ θ, m θ < 1 := by
    have hs : ∑ θ, (πs : Θ → ℝ) θ = 1 := πs.2.2
    have h1 : (πs : Θ → ℝ) θ1 - m θ1 ≤ ∑ θ, ((πs : Θ → ℝ) θ - m θ) :=
      Finset.single_le_sum (f := fun θ => (πs : Θ → ℝ) θ - m θ)
        (fun θ _ => by linarith [hm1 θ]) (Finset.mem_univ θ1)
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hm0 : 0 ≤ ∑ θ, m θ := Finset.sum_nonneg fun θ _ => hm θ
  have : (∑ θ, m θ) * F (poolB πs m hm) < 1 := by nlinarith
  have : wst q b πs * ((∑ θ, m θ) * F (poolB πs m hm)) < wst q b πs := by nlinarith
  linarith

end Opt

end Marg

end SelectiveDisclosure

namespace SelectiveDisclosure

namespace Marg

open Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem coord_le_one {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (θ : Θ) : μ θ ≤ 1 :=
  (Finset.single_le_sum (fun θ' _ => hμ.1 θ') (Finset.mem_univ θ)).trans_eq hμ.2

/-- the closed graph of one-pool splits with a lower bound `c` on the revealed weight of `θ₁` -/
def poolGraph (c : ℝ) (θ1 : Θ) : Set ((Θ → ℝ) × (Θ → ℝ)) :=
  {z | (z.1 ∈ stdSimplex ℝ Θ ∧ (∀ θ, 0 ≤ z.2 θ) ∧ ∀ θ, z.2 θ ≤ z.1 θ) ∧ c ≤ z.1 θ1 - z.2 θ1}

theorem isClosed_poolGraph (c : ℝ) (θ1 : Θ) : IsClosed (poolGraph c θ1) := by
  have e : poolGraph c θ1 = (Prod.fst ⁻¹' stdSimplex ℝ Θ ∩
      ((⋂ θ, {z : (Θ → ℝ) × (Θ → ℝ) | 0 ≤ z.2 θ}) ∩ ⋂ θ, {z | z.2 θ ≤ z.1 θ})) ∩
      {z | c ≤ z.1 θ1 - z.2 θ1} := by
    ext z; simp [poolGraph]
  rw [e]
  refine IsClosed.inter (IsClosed.inter ((isClosed_stdSimplex ℝ Θ).preimage continuous_fst)
    (IsClosed.inter (isClosed_iInter fun θ => isClosed_le continuous_const ?_)
      (isClosed_iInter fun θ => isClosed_le ?_ ?_))) (isClosed_le continuous_const ?_)
  · exact (continuous_apply θ).comp continuous_snd
  · exact (continuous_apply θ).comp continuous_snd
  · exact (continuous_apply θ).comp continuous_fst
  · exact ((continuous_apply θ1).comp continuous_fst).sub ((continuous_apply θ1).comp continuous_snd)

theorem poolGraph_K {c : ℝ} {θ1 : Θ} :
    ∀ z ∈ poolGraph c θ1, z.2 ∈ Set.pi Set.univ fun _ : Θ => Set.Icc (0 : ℝ) 1 :=
  fun z hz θ _ => ⟨hz.1.2.1 θ, (hz.1.2.2 θ).trans (coord_le_one hz.1.1 θ)⟩

theorem isCompact_K : IsCompact (Set.pi Set.univ fun _ : Θ => Set.Icc (0 : ℝ) 1) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- the best value of a constrained one-pool split -/
noncomputable def poolSup (E : Environment Θ A) (c : ℝ) (θ1 : Θ) (μ : Θ → ℝ) : ℝ :=
  sSup ((fun m => poolVal E (μ, m).1 (μ, m).2) '' {m | (μ, m) ∈ poolGraph c θ1})

variable (E : Environment Θ A) [Nonempty A]

theorem usc_on_graph (c : ℝ) (θ1 : Θ) :
    UpperSemicontinuousOn (fun z : (Θ → ℝ) × (Θ → ℝ) => poolVal E z.1 z.2) (poolGraph c θ1) :=
  usc_poolVal E fun z hz => hz.1.2.1

theorem fib_compact (c : ℝ) (θ1 : Θ) (μ : Θ → ℝ) : IsCompact {m | (μ, m) ∈ poolGraph c θ1} :=
  isCompact_K.of_isClosed_subset
    ((isClosed_poolGraph c θ1).preimage (continuous_const.prodMk continuous_id))
    (fun m hm => poolGraph_K _ hm)

theorem fib_usc (c : ℝ) (θ1 : Θ) (μ : Θ → ℝ) :
    UpperSemicontinuousOn (fun m => poolVal E (μ, m).1 (μ, m).2) {m | (μ, m) ∈ poolGraph c θ1} :=
  fun m hm => CavW.usc_comp (usc_on_graph E c θ1 _ hm)
    (continuous_const.prodMk continuous_id).continuousWithinAt (fun m' hm' => hm')

theorem le_poolSup {c : ℝ} {θ1 : Θ} {μ m : Θ → ℝ} (h : (μ, m) ∈ poolGraph c θ1) :
    poolVal E μ m ≤ poolSup E c θ1 μ :=
  le_csSup ((fib_usc E c θ1 μ).bddAbove_of_isCompact (fib_compact c θ1 μ)) ⟨m, h, rfl⟩

theorem usc_poolSup (c : ℝ) (θ1 : Θ) :
    UpperSemicontinuousOn (poolSup E c θ1) {μ | μ ∈ stdSimplex ℝ Θ ∧ c ≤ μ θ1} :=
  usc_sSup_of_isClosed' (isClosed_poolGraph c θ1) isCompact_K (fun z hz => poolGraph_K z hz)
    (usc_on_graph E c θ1) fun μ hμ => ⟨0, ⟨hμ.1, fun θ => le_refl _, fun θ => hμ.1.1 θ⟩,
      by simpa using hμ.2⟩

theorem poolSup_attained {c : ℝ} {θ1 : Θ} {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (hc : c ≤ μ θ1) : ∃ m, (μ, m) ∈ poolGraph c θ1 ∧ poolSup E c θ1 μ = poolVal E μ m := by
  have h0 : (μ, (0 : Θ → ℝ)) ∈ poolGraph c θ1 :=
    ⟨⟨hμ, fun θ => le_refl _, fun θ => hμ.1 θ⟩, by simpa using hc⟩
  obtain ⟨m, hm, hmax⟩ := (fib_usc E c θ1 μ).exists_isMaxOn ⟨0, h0⟩ (fib_compact c θ1 μ)
  refine ⟨m, hm, IsGreatest.csSup_eq ⟨⟨m, hm, rfl⟩, ?_⟩⟩
  rintro _ ⟨m', hm', rfl⟩; exact hmax hm'

variable {σstar : ProbabilityMeasure (Belief Θ)}

/-- **Margin lemma.** Near a non-credible posterior `π*` of the unique optimal experiment, every
one-pool split is worth less than `u(θ₁) − η`, and one revealing `θ₁` with weight at least
`π*(θ₁)/4` is worth less than `ū(π*) − η`. -/
theorem margin (hA2 : E.IsUniqueOptimal σstar) {πs : Belief Θ} (hπ : Induces σstar πs)
    {θ1 : Θ} (hθ1 : 0 < (πs : Θ → ℝ) θ1) (hnc : E.uBar πs < E.uState θ1) :
    ∃ η > 0, ∃ r > 0, ∀ μ ∈ stdSimplex ℝ Θ, ‖μ - (πs : Θ → ℝ)‖ ≤ r →
      ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ μ θ) →
        poolVal E μ m ≤ E.uState θ1 - η ∧
        ((πs : Θ → ℝ) θ1 / 4 ≤ μ θ1 - m θ1 → poolVal E μ m ≤ E.uBar πs - η) := by
  set c := (πs : Θ → ℝ) θ1 / 4 with hcdef
  have hc0 : 0 < c := by positivity
  have hπs : (πs : Θ → ℝ) ∈ stdSimplex ℝ Θ := πs.2
  -- bounds at `π*`
  have hb0 : poolSup E (-2) θ1 (πs : Θ → ℝ) ≤ E.uBar πs := by
    obtain ⟨m, hm, he⟩ := poolSup_attained E hπs (c := -2) (θ1 := θ1)
      (by linarith [hπs.1 θ1])
    rw [he]; exact pool_le E hA2 hπ m hm.1.2.2 hm.1.2.1
  have hbc : poolSup E c θ1 (πs : Θ → ℝ) < E.uBar πs := by
    obtain ⟨m, hm, he⟩ := poolSup_attained E hπs (c := c) (θ1 := θ1) (by linarith)
    rw [he]
    exact pool_lt E hA2 hπ hnc m hm.1.2.2 hm.1.2.1 (by linarith [hm.2])
  set η := min ((E.uBar πs - poolSup E c θ1 (πs : Θ → ℝ)) / 2) ((E.uState θ1 - E.uBar πs) / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ (E.uBar πs - poolSup E c θ1 (πs : Θ → ℝ)) / 2 := min_le_left _ _
  have hη2 : η ≤ (E.uState θ1 - E.uBar πs) / 2 := min_le_right _ _
  have e0 := usc_poolSup E (-2) θ1 _ ⟨hπs, by linarith [hπs.1 θ1]⟩ (E.uBar πs + η) (by linarith)
  have ec := usc_poolSup E c θ1 _ ⟨hπs, by linarith⟩ (poolSup E c θ1 (πs : Θ → ℝ) + η)
    (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at e0 ec
  obtain ⟨ε0, hε0, h0⟩ := e0
  obtain ⟨ε1, hε1, h1⟩ := ec
  refine ⟨η, hη, min (min (ε0 / 2) (ε1 / 2)) c, lt_min (lt_min (by positivity) (by positivity)) hc0,
    fun μ hμ hr m hm0 hm1 => ?_⟩
  have hr0 : ‖μ - (πs : Θ → ℝ)‖ < ε0 :=
    lt_of_le_of_lt (hr.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith)
  have hr1 : ‖μ - (πs : Θ → ℝ)‖ < ε1 :=
    lt_of_le_of_lt (hr.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
  have hrc : ‖μ - (πs : Θ → ℝ)‖ ≤ c := hr.trans (min_le_right _ _)
  have hcoord : |μ θ1 - (πs : Θ → ℝ) θ1| ≤ ‖μ - (πs : Θ → ℝ)‖ := by
    have := norm_le_pi_norm (μ - (πs : Θ → ℝ)) θ1
    simpa [Real.norm_eq_abs] using this
  have hμ1 : c ≤ μ θ1 := by rw [abs_le] at hcoord; linarith
  have hmθ1 : m θ1 ≤ μ θ1 := hm1 θ1
  constructor
  · have hmem : (μ, m) ∈ poolGraph (-2) θ1 :=
      ⟨⟨hμ, hm0, hm1⟩, by linarith [coord_le_one hμ θ1, hm0 θ1]⟩
    have := h0 (by rw [dist_eq_norm]; exact hr0) ⟨hμ, by linarith [hμ.1 θ1]⟩
    have := le_poolSup E hmem
    linarith
  · intro hrev
    have hmem : (μ, m) ∈ poolGraph c θ1 := ⟨⟨hμ, hm0, hm1⟩, hrev⟩
    have := h1 (by rw [dist_eq_norm]; exact hr1) ⟨hμ, hμ1⟩
    have := le_poolSup E hmem
    linarith

end Marg

end SelectiveDisclosure


open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (σstar : MeasureTheory.ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) (πs : Belief Θ) (hπ : Induces σstar πs) (θ1 : Θ)
    (hθ1 : 0 < (πs : Θ → ℝ) θ1) (hnc : E.uBar πs < E.uState θ1) :
    ∃ η > 0, ∃ r > 0, ∀ μ ∈ stdSimplex ℝ Θ, ‖μ - (πs : Θ → ℝ)‖ ≤ r →
      ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ μ θ) →
        (∑ θ, m θ) * E.uBar m + ∑ θ, (μ θ - m θ) * E.uState θ ≤ E.uState θ1 - η ∧
        ((πs : Θ → ℝ) θ1 / 4 ≤ μ θ1 - m θ1 →
          (∑ θ, m θ) * E.uBar m + ∑ θ, (μ θ - m θ) * E.uState θ ≤ E.uBar πs - η) :=
  SelectiveDisclosure.Marg.margin E hA2 hπ hθ1 hnc
