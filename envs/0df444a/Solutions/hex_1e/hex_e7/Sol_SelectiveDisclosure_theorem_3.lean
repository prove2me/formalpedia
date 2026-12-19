-- Prove2me | solution 1 for SelectiveDisclosure.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:02:26.616682+00:00
-- url     : https://prove2.me/submissions/a90f73a6-238d-48a2-8a71-c6efb10743c6

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU
import Theorems.hex_ae.hex_61.Thm_SelectiveDisclosure_continuation_fixed_point
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open scoped ENNReal
variable {X Y : Type*}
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
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤
attribute [local instance] measPlay
theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top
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
theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
theorem leafSet_eq_singleton {p : PMF ℕ} {P : Play Θ} (hP : Feasible p P) :
    leafSet p P.θ P.t P.hs P.D = {P} := by
  ext Q
  simp only [leafSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    cases P; cases Q; simp_all
  · rintro rfl; exact ⟨hP, rfl, rfl, rfl, rfl⟩
variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}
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
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
noncomputable def nodeLaw (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) : PMF (Play Θ) :=
  (σs.addRun θ t (t + 1 - h.length) h).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)
theorem nodeLaw_apply (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (P : Play Θ)
    (hθ : P.θ = θ) (ht : P.t = t) :
    nodeLaw σs θ t h P = σs.addRun θ t (t + 1 - h.length) h P.hs * σs.disclose t P.hs P.D := by
  unfold nodeLaw
  rw [bind_apply_key _ _ (fun Q => Q.hs)]
  · rw [PMF.map_apply, tsum_eq_single P.D]
    · obtain ⟨θ', t', hs, D⟩ := P
      simp only at hθ ht ⊢
      subst hθ ht
      simp
    · intro D hD
      rw [if_neg]
      intro hP; apply hD; rw [hP]
  · intro hs Q hQ
    simp only [PMF.support_map, Set.mem_image] at hQ
    obtain ⟨D, _, rfl⟩ := hQ; rfl
theorem nodeLaw_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) {P : Play Θ}
    (hP : nodeLaw σs θ t h P ≠ 0) :
    P.θ = θ ∧ P.t = t ∧ σs.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 ∧
      σs.disclose t P.hs P.D ≠ 0 := by
  unfold nodeLaw at hP
  rw [← PMF.mem_support_iff] at hP
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hP
  obtain ⟨hs, hhs, D, hD, rfl⟩ := hP
  exact ⟨rfl, rfl, (PMF.mem_support_iff _ _).1 hhs, (PMF.mem_support_iff _ _).1 hD⟩
variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}
attribute [local instance] measPlay
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ : Type*} {K : Type*} [LinearOrder K] [WellFoundedLT K]
structure LexData (Θ : Type*) (K : Type*) (p : PMF ℕ) where
  κ : Play Θ → K
  w : Play Θ → ENNReal
  pos : ∀ P ∈ feasibleSet p, w P ≠ 0
  fin : ∀ k, ∑' P, ({P | P ∈ feasibleSet p ∧ κ P = k}).indicator w P ≠ ⊤
variable {p : PMF ℕ} (L : LexData Θ K p)
noncomputable def LexData.S (X : Set (Play Θ)) : ENNReal := ∑' P, X.indicator L.w P
noncomputable def LexData.key (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) : K :=
  wellFounded_lt.min (L.κ '' (B ∩ feasibleSet p)) (hB.image _)
def LexData.cls (k : K) : Set (Play Θ) := {P | P ∈ feasibleSet p ∧ L.κ P = k}
open Classical in
noncomputable def LexData.nu : ConditionalLaw (Play Θ) := fun B C =>
  if hB : (B ∩ feasibleSet p).Nonempty then
    L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB))
  else 0
theorem LexData.S_mono {X Y : Set (Play Θ)} (h : X ⊆ Y) : L.S X ≤ L.S Y :=
  ENNReal.tsum_le_tsum fun P => Set.indicator_le_indicator_of_subset h (fun _ => by simp) P
theorem LexData.S_empty_of {X : Set (Play Θ)} (h : X = ∅) : L.S X = 0 := by
  subst h; simp [LexData.S]
theorem LexData.key_mem (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    ∃ P ∈ B ∩ feasibleSet p, L.κ P = L.key B hB :=
  wellFounded_lt.min_mem (L.κ '' (B ∩ feasibleSet p)) (hB.image _)
theorem LexData.key_le (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) {P : Play Θ}
    (hP : P ∈ B ∩ feasibleSet p) : L.key B hB ≤ L.κ P :=
  not_lt.1 (wellFounded_lt.not_lt_min (L.κ '' (B ∩ feasibleSet p)) (x := L.κ P) ⟨P, hP, rfl⟩)
theorem LexData.key_eq (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) (k : K)
    (hk : ∃ P ∈ B ∩ feasibleSet p, L.κ P = k) (hmin : ∀ P ∈ B ∩ feasibleSet p, k ≤ L.κ P) :
    L.key B hB = k := by
  obtain ⟨P, hP, rfl⟩ := hk
  obtain ⟨Q, hQ, hQk⟩ := L.key_mem B hB
  exact le_antisymm (L.key_le B hB hP) (hQk ▸ hmin Q hQ)
theorem LexData.S_cls_pos (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.S (B ∩ L.cls (L.key B hB)) ≠ 0 := by
  obtain ⟨P, hP, hPk⟩ := L.key_mem B hB
  have hmem : P ∈ B ∩ L.cls (L.key B hB) := ⟨hP.1, hP.2, hPk⟩
  have := ENNReal.le_tsum (f := fun Q => (B ∩ L.cls (L.key B hB)).indicator L.w Q) P
  rw [Set.indicator_of_mem hmem] at this
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (L.pos P hP.2)) this)
theorem LexData.S_cls_ne_top (X : Set (Play Θ)) (k : K) : L.S (X ∩ L.cls k) ≠ ⊤ :=
  ne_top_of_le_ne_top (L.fin k) (L.S_mono Set.inter_subset_right)
theorem LexData.nu_eq (B C : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.nu B C = L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB)) := by
  unfold LexData.nu; rw [dif_pos hB]
theorem LexData.isCPS : IsCPS p L.nu where
  empty := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B ∅ hB', L.S_empty_of (by simp), ENNReal.zero_div]
  univ := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_univ]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  iUnion := fun B hBF hB C hC => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    simp only [L.nu_eq B _ hB']
    set G := L.cls (L.key B hB')
    have hpt : ∀ P, (B ∩ (⋃ i, C i) ∩ G).indicator L.w P =
        ∑' i, (B ∩ C i ∩ G).indicator L.w P := by
      intro P
      by_cases hP : P ∈ B ∩ (⋃ i, C i) ∩ G
      · obtain ⟨⟨hPB, hPC⟩, hPG⟩ := hP
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hPC
        rw [Set.indicator_of_mem (show P ∈ B ∩ (⋃ i, C i) ∩ G from ⟨⟨hPB, hPC⟩, hPG⟩), tsum_eq_single j]
        · rw [Set.indicator_of_mem (show P ∈ B ∩ C j ∩ G from ⟨⟨hPB, hj⟩, hPG⟩)]
        · intro i hi
          rw [Set.indicator_of_notMem]
          rintro ⟨⟨-, hi'⟩, -⟩
          exact Set.disjoint_left.1 (hC i j hi) hi' hj
      · rw [Set.indicator_of_notMem hP]
        symm
        refine ENNReal.tsum_eq_zero.2 fun i => Set.indicator_of_notMem ?_ _
        rintro ⟨⟨hPB, hPC⟩, hPG⟩
        exact hP ⟨⟨hPB, Set.mem_iUnion.2 ⟨i, hPC⟩⟩, hPG⟩
    unfold LexData.S
    simp only [hpt]
    rw [ENNReal.tsum_comm, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    simp only [div_eq_mul_inv]
  supported := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_self]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  chain := fun C B A' hCB hBA hAF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by
      rwa [Set.inter_eq_left.2 (hBA.trans hAF)]
    have hA' : (A' ∩ feasibleSet p).Nonempty := hB'.mono (Set.inter_subset_inter_left _ hBA)
    rw [L.nu_eq B C hB', L.nu_eq A' B hA', L.nu_eq A' C hA']
    have hle : L.key A' hA' ≤ L.key B hB' := by
      obtain ⟨P, hP, hPk⟩ := L.key_mem B hB'
      rw [← hPk]
      exact L.key_le A' hA' ⟨hBA hP.1, hP.2⟩
    rcases hle.lt_or_eq with hlt | heq
    · have h0 : A' ∩ B ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAB hPc
        have := L.key_le B hB' ⟨hAB.2, hPc.1⟩
        rw [hPc.2] at this
        exact absurd hlt (not_lt.2 this)
      have h0' : A' ∩ C ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAC hPc
        have : P ∈ A' ∩ B ∩ L.cls (L.key A' hA') := ⟨⟨hAC.1, hCB hAC.2⟩, hPc⟩
        rw [h0] at this
        exact this
      rw [L.S_empty_of h0, L.S_empty_of h0']
      simp only [ENNReal.zero_div, mul_zero]
    · rw [← heq]
      have e1 : B ∩ C = C := Set.inter_eq_right.2 hCB
      have e2 : A' ∩ B = B := Set.inter_eq_right.2 hBA
      have e3 : A' ∩ C = C := Set.inter_eq_right.2 (hCB.trans hBA)
      rw [e1, e2, e3]
      have hpos : L.S (B ∩ L.cls (L.key A' hA')) ≠ 0 := heq ▸ L.S_cls_pos B hB'
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (L.S _),
        ENNReal.inv_mul_cancel hpos (L.S_cls_ne_top _ _), one_mul]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
inductive SAct (Θ : Type*) where
  | exp (σ : Experiment Θ) (o : ℕ)
  | stop
  | disc (D : Finset ℕ)
abbrev Sig (Θ : Type*) := List (ℕ × SAct Θ)
noncomputable def stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
noncomputable def pathProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r
theorem addRun_factor (G : SenderStrategy Θ) (θ : Θ) (t m : ℕ) :
    ∀ (ys pre hs : Hist Θ), pre ++ ys <+: hs →
      G.addRun θ t (m + ys.length) pre hs =
        stepProb G θ t pre ys * G.addRun θ t m (pre ++ ys) hs := by
  intro ys
  induction ys with
  | nil => intro pre hs _; simp [stepProb]
  | cons y ys ih =>
    intro pre hs hpre
    have hpre' : pre ++ [y] ++ ys <+: hs := by simpa using hpre
    have h1 : m + (y :: ys).length = (m + ys.length) + 1 := by simp; omega
    rw [h1, addRun_step G θ t (m + ys.length) pre hs y
      ((List.prefix_append (pre ++ [y]) ys).trans hpre'), ih (pre ++ [y]) hs hpre']
    simp only [stepProb, List.append_assoc, List.singleton_append]
    ring
theorem playLaw_node (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs) :
    playLaw E p G P = E.prior θ * p t * pathProb G θ t h * nodeLaw G θ t h P := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨zs, hz⟩ := hpre
  rw [playLaw_apply, nodeLaw_apply G θ t _ P hθ ht, ← hz, List.cons_append, fullHistLaw_cons, hθ, ht]
  have hl : t = (t + 1 - (x0 :: r).length) + r.length := by simp at hlen ⊢; omega
  rw [show (x0 :: (r ++ zs)) = [x0] ++ r ++ zs by simp]
  have hA := addRun_factor G θ t (t + 1 - (x0 :: r).length) r [x0] ([x0] ++ r ++ zs)
    (List.prefix_append _ _)
  rw [← hl] at hA
  rw [hA]
  simp only [pathProb, List.singleton_append]
  ring
theorem nodeLaw_child (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (x : Experiment Θ × ℕ) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hpre : h ++ [x] <+: P.hs) :
    nodeLaw G θ t h P = G.next t h (some x.1) * x.1 θ x.2 * nodeLaw G θ t (h ++ [x]) P := by
  rw [nodeLaw_apply G θ t _ P hθ ht, nodeLaw_apply G θ t _ P hθ ht]
  have : t + 1 - h.length = (t + 1 - (h ++ [x]).length) + 1 := by simp; omega
  rw [this, addRun_step G θ t _ h P.hs x hpre]
  ring
theorem nodeLaw_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.next t h none * G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP]
  have : t + 1 - h.length = (t - h.length) + 1 := by omega
  rw [this, addRun_self]
theorem nodeLaw_full (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP, hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]
theorem addRun_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (n : ℕ)
    (hnext : ∀ h' : Hist Θ, n ≤ h'.length → G.next t h' = G'.next t h') :
    ∀ (m : ℕ) (h : Hist Θ), n ≤ h.length → G.addRun θ t m h = G'.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h _; rfl
  | succ m ih =>
    intro h hh
    simp only [SenderStrategy.addRun]
    rw [hnext h hh]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some σ =>
      simp only
      congr 1
      funext s
      exact ih _ (by simp; omega)
theorem nodeLaw_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hnext : ∀ h' : Hist Θ, h.length ≤ h'.length → G.next t h' = G'.next t h')
    (hdisc : ∀ h' : Hist Θ, h.length ≤ h'.length → G.disclose t h' = G'.disclose t h') :
    nodeLaw G θ t h = nodeLaw G' θ t h := by
  unfold nodeLaw
  rw [addRun_congr G G' θ t h.length hnext _ h le_rfl]
  ext P
  simp only [PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hq : G'.addRun θ t (t + 1 - h.length) h hs = 0
  · simp [hq]
  · rw [hdisc hs (addRun_support G' θ t _ h hs hq).1.length_le]
noncomputable def expDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → Sig Θ
  | _, [] => []
  | pre, y :: ys => (if G.next t pre (some y.1) = 0 then [(pre.length, SAct.exp y.1 y.2)] else []) ++
      expDevs G t (pre ++ [y]) ys
noncomputable def prefDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Sig Θ
  | [] => []
  | x0 :: r => (if G.init x0.1 = 0 then [(0, SAct.exp x0.1 x0.2)] else []) ++ expDevs G t [x0] r
noncomputable def stopDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : Sig Θ :=
  if hs.length ≤ t ∧ G.next t hs none = 0 then [(hs.length, SAct.stop)] else []
noncomputable def discDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  if G.disclose t hs D = 0 then [(hs.length, SAct.disc D)] else []
noncomputable def devs (G : SenderStrategy Θ) (P : Play Θ) : Sig Θ :=
  prefDevs G P.t P.hs ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D
theorem expDevs_append (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      expDevs G t pre (ys ++ zs) = expDevs G t pre ys ++ expDevs G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [expDevs]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, expDevs, ih, List.append_assoc, List.singleton_append, List.nil_append]
theorem prefDevs_append (G : SenderStrategy Θ) (t : ℕ) (h zs : Hist Θ) (hne : h ≠ []) :
    prefDevs G t (h ++ zs) = prefDevs G t h ++ expDevs G t h zs := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, prefDevs, expDevs_append, List.append_assoc, List.singleton_append, List.nil_append]
theorem expDevs_nil_of_stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≠ 0 → expDevs G t pre ys = [] := by
  intro ys
  induction ys with
  | nil => intro pre _; rfl
  | cons y ys ih =>
    intro pre hne
    simp only [stepProb, ne_eq, mul_eq_zero, not_or] at hne
    simp only [expDevs, hne.1.1, if_false, List.nil_append]
    exact ih _ hne.2
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
open Classical in
noncomputable def forced (G : SenderStrategy Θ) (s : Sig Θ) : SenderStrategy Θ where
  init := if hx : ∃ σ o, (0, SAct.exp σ o) ∈ s then PMF.pure hx.choose else G.init
  next t h := if hx : ∃ σ o, (h.length, SAct.exp σ o) ∈ s then PMF.pure (some hx.choose)
    else if (h.length, SAct.stop) ∈ s then PMF.pure none else G.next t h
  disclose t hs := if hx : ∃ D, (hs.length, SAct.disc D) ∈ s then PMF.pure hx.choose
    else G.disclose t hs
theorem forced_init_of (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 ≠ 0) :
    (forced G s).init = G.init := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨σ, o, hσ⟩
  exact hs _ hσ rfl
theorem forced_init_exp (G : SenderStrategy Θ) (s : Sig Θ) (σ : Experiment Θ) (o : ℕ)
    (hmem : (0, SAct.exp σ o) ∈ s) (huniq : ∀ e ∈ s, e.1 = 0 → e = (0, SAct.exp σ o)) :
    (forced G s).init = PMF.pure σ := by
  simp only [forced]
  have hx : ∃ σ' o', (0, SAct.exp σ' o') ∈ s := ⟨σ, o, hmem⟩
  rw [dif_pos hx]
  obtain ⟨o', ho'⟩ := hx.choose_spec
  have := huniq _ ho' rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this.1]
theorem forced_next_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hs : ∀ e ∈ s, e.1 ≠ h.length) : (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg]
  · intro hm; exact hs _ hm rfl
  · rintro ⟨σ, o, hσ⟩; exact hs _ hσ rfl
theorem forced_next_exp (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (σ : Experiment Θ) (o : ℕ) (hmem : (h.length, SAct.exp σ o) ∈ s)
    (huniq : ∀ e ∈ s, e.1 = h.length → e = (h.length, SAct.exp σ o)) :
    (forced G s).next t h = PMF.pure (some σ) := by
  simp only [forced]
  have hx : ∃ σ' o', (h.length, SAct.exp σ' o') ∈ s := ⟨σ, o, hmem⟩
  rw [dif_pos hx]
  obtain ⟨o', ho'⟩ := hx.choose_spec
  have := huniq _ ho' rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this.1]
theorem forced_next_stop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hmem : (h.length, SAct.stop) ∈ s) (hnoexp : ∀ σ o, (h.length, SAct.exp σ o) ∉ s) :
    (forced G s).next t h = PMF.pure none := by
  simp only [forced]
  rw [dif_neg, if_pos hmem]
  rintro ⟨σ, o, hσ⟩; exact hnoexp σ o hσ
theorem forced_next_nostop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hstop : (h.length, SAct.stop) ∉ s) (hnoexp : ∀ σ o, (h.length, SAct.exp σ o) ∉ s) :
    (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg hstop]
  rintro ⟨σ, o, hσ⟩; exact hnoexp σ o hσ
theorem forced_disc_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ)
    (hno : ∀ D, (hs.length, SAct.disc D) ∉ s) : (forced G s).disclose t hs = G.disclose t hs := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨D, hD⟩; exact hno D hD
theorem forced_disc_dev (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hmem : (hs.length, SAct.disc D) ∈ s)
    (huniq : ∀ D', (hs.length, SAct.disc D') ∈ s → D' = D) :
    (forced G s).disclose t hs = PMF.pure D := by
  simp only [forced]
  have hx : ∃ D', (hs.length, SAct.disc D') ∈ s := ⟨D, hmem⟩
  rw [dif_pos hx, huniq _ hx.choose_spec]
theorem expDevs_pos (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys,
      pre.length ≤ e.1 ∧ e.1 < pre.length + ys.length := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with h0
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := ih _ e he
      simp at this ⊢; omega
theorem prefDevs_pos (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, e.1 < h.length := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := expDevs_pos G t r [x0] e he
      simp at this ⊢; omega
theorem prefDevs_snoc (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    prefDevs G t (h ++ [y]) = prefDevs G t h ++
      (if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1 y.2)] else []) := by
  rw [prefDevs_append G t h [y] hne]
  simp [expDevs]
theorem stepProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ) (y : Experiment Θ × ℕ),
      stepProb G θ t pre (ys ++ [y]) =
        stepProb G θ t pre ys * G.next t (pre ++ ys) (some y.1) * y.1 θ y.2 := by
  intro ys
  induction ys with
  | nil => intro pre y; simp [stepProb]
  | cons z ys ih =>
    intro pre y
    simp only [List.cons_append, stepProb, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring
theorem pathProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    pathProb G θ t (h ++ [y]) = pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, pathProb, stepProb_append, List.singleton_append, List.nil_append]
  ring
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem pathProb_forced_ne_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ l : Sig Θ, (∀ e ∈ l, h.length ≤ e.1) →
      pathProb (forced G (prefDevs G t h ++ l)) θ t h ≠ 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ hpos l hl
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb, stepProb, mul_one]
      have hy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
      refine mul_ne_zero ?_ hy
      simp only [List.nil_append, List.length_singleton] at hl
      by_cases h0 : G.init y.1 = 0
      · have hpd : prefDevs G t [y] = [(0, SAct.exp y.1 y.2)] := by simp [prefDevs, expDevs, h0]
        rw [hpd, forced_init_exp G _ y.1 y.2 (by simp)]
        · simp
        · intro e he he0
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with he | he
          · exact he
          · have := hl e he; omega
      · have hpd : prefDevs G t [y] = [] := by simp [prefDevs, expDevs, h0]
        rw [hpd, List.nil_append, forced_init_of G l (fun e he => by have := hl e he; omega)]
        exact h0
    · rw [pathProb_append _ θ t h hh y]
      have hpd := prefDevs_snoc G t h hh y
      set B : Sig Θ := if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1 y.2)] else [] with hB
      rw [hpd, List.append_assoc]
      have hBl : ∀ e ∈ B ++ l, h.length ≤ e.1 := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hB] at he; split_ifs at he
          · simp only [List.mem_singleton] at he; subst he; exact le_rfl
          · simp at he
        · have := hl e he; simp at this; omega
      refine mul_ne_zero (mul_ne_zero (ih hh (fun x hx => hpos x (by simp [hx])) _ hBl) ?_)
        (hpos y (by simp))
      have hpre := prefDevs_pos G t h
      by_cases hg : G.next t h (some y.1) = 0
      · have hBe : B = [(h.length, SAct.exp y.1 y.2)] := by rw [hB, if_pos hg]
        rw [forced_next_exp G _ t h y.1 y.2 (by rw [hBe]; simp)]
        · simp
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe] at he
            rcases List.mem_append.1 he with he | he
            · simpa using he
            · have := hl e he; simp at this; omega
      · have hBe : B = [] := by rw [hB, if_neg hg]
        rw [forced_next_of G _ t h]
        · exact hg
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe, List.nil_append] at he
            have := hl e he; simp at this; omega
theorem devs_pos_ge (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    ∀ e ∈ stopDevs G t hs ++ discDevs G t hs D, e.1 = hs.length := by
  intro e he
  simp only [stopDevs, discDevs, List.mem_append] at he
  rcases he with he | he <;> split_ifs at he <;> simp_all
theorem playLaw_forced_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (P : Play Θ) (hP : Feasible p P) : playLaw E p (forced G (devs G P)) P ≠ 0 := by
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  set s := devs G P with hs
  have hs' : s = prefDevs G P.t P.hs ++ (stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [hs, devs, List.append_assoc]
  rw [playLaw_node E p _ P.θ P.t P.hs hne hlen P rfl rfl (List.prefix_refl _)]
  have hpre := prefDevs_pos G P.t P.hs
  have hl := devs_pos_ge G P.t P.hs P.D
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos _) hpt) ?_) ?_
  · rw [hs']
    exact pathProb_forced_ne_zero G P.θ P.t P.hs hne hpos _ (fun e he => (hl e he).ge)
  ·
    have hdisc : (forced G s).disclose P.t P.hs P.D ≠ 0 := by
      by_cases hd : G.disclose P.t P.hs P.D = 0
      · rw [forced_disc_dev G s P.t P.hs P.D]
        · simp
        · rw [hs']; simp [discDevs, hd]
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs] at h1; exact h1.2
      · rw [forced_disc_of]
        · exact hd
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs, hd] at h1
    rcases Nat.lt_or_ge P.hs.length (P.t + 1) with hlt | hge
    · rw [nodeLaw_stop _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      refine mul_ne_zero ?_ hdisc
      have hnoexp : ∀ σ o, (P.hs.length, SAct.exp σ o) ∉ s := by
        intro σ o hσ
        rw [hs'] at hσ
        simp only [List.mem_append] at hσ
        rcases hσ with h1 | h1 | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs] at h1
        · simp [discDevs] at h1
      by_cases hn : G.next P.t P.hs none = 0
      · rw [forced_next_stop G s P.t P.hs ?_ hnoexp]
        · simp
        · rw [hs']; simp [stopDevs, hn]; omega
      · rw [forced_next_nostop G s P.t P.hs ?_ hnoexp]
        · exact hn
        · intro h1
          rw [hs'] at h1
          simp only [List.mem_append] at h1
          rcases h1 with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs, hn] at h1
          · simp [discDevs] at h1
    · rw [nodeLaw_full _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      exact hdisc
theorem nodeLaw_forced_prefix (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeLaw (forced G (prefDevs G t h)) θ t h = nodeLaw G θ t h := by
  have hpre := prefDevs_pos G t h
  apply nodeLaw_congr
  · intro h' hh'
    exact forced_next_of G _ t h' (fun e he he' => by have := hpre e he; omega)
  · intro h' hh'
    exact forced_disc_of G _ t h' (fun D hD => by have := hpre _ hD; simp at this; omega)
theorem devs_of_support (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs)
    (hPL : playLaw E p (forced G (prefDevs G t h)) P ≠ 0) : devs G P = prefDevs G t h := by
  rw [playLaw_node E p _ θ t h hne hlen P hθ ht hpre, nodeLaw_forced_prefix] at hPL
  have hN : nodeLaw G θ t h P ≠ 0 := fun h0 => hPL (by rw [h0, mul_zero])
  rw [nodeLaw_apply G θ t h P hθ ht] at hN
  have hA : G.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 := fun h0 => hN (by rw [h0, zero_mul])
  have hDd : G.disclose t P.hs P.D ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  obtain ⟨ys, hys⟩ := hpre
  have hsupp := addRun_support G θ t _ h P.hs hA
  rw [← hys] at hsupp hA
  simp only [List.length_append] at hsupp
  have hm : t + 1 - h.length = (t + 1 - h.length - ys.length) + ys.length := by omega
  rw [hm, addRun_factor G θ t _ ys h _ (List.prefix_refl _)] at hA
  have hstep : stepProb G θ t h ys ≠ 0 := fun h0 => hA (by rw [h0, zero_mul])
  have hrest : G.addRun θ t (t + 1 - h.length - ys.length) (h ++ ys) (h ++ ys) ≠ 0 :=
    fun h0 => hA (by rw [h0, mul_zero])
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne, expDevs_nil_of_stepProb G θ t ys h hstep]
  have hstop : stopDevs G t (h ++ ys) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, hz⟩
    have : t + 1 - h.length - ys.length = (t - h.length - ys.length) + 1 := by
      simp at hl; omega
    rw [this, addRun_self] at hrest
    exact hrest hz
  have hdisc : discDevs G t (h ++ ys) P.D = [] := by
    unfold discDevs; rw [if_neg]; rw [hys]; exact hDd
  rw [hstop, hdisc]
  simp
theorem devs_of_support_disc (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ)
    (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hP : P.hs = hs)
    (hPL : playLaw E p (forced G (prefDevs G t hs ++ stopDevs G t hs)) P ≠ 0) :
    devs G P = prefDevs G t hs ++ stopDevs G t hs := by
  have hpre := prefDevs_pos G t hs
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])] at hPL
  have hN : nodeLaw (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs P ≠ 0 :=
    fun h0 => hPL (by rw [h0, mul_zero])
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs =
      G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  have hDd : G.disclose t hs P.D ≠ 0 := by
    rcases Nat.lt_or_ge hs.length (t + 1) with hlt | hge
    · rw [nodeLaw_stop _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact fun h0 => hN (by rw [h0, mul_zero])
    · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact hN
  unfold devs
  rw [ht, hP]
  have : discDevs G t hs P.D = [] := by unfold discDevs; rw [if_neg hDd]
  rw [this, List.append_nil]
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
structure GenRank (Θ : Type*) (K : Type*) [LinearOrder K] where
  κ' : ℕ → Sig Θ → K
  inj : ∀ t t' s s', κ' t s = κ' t' s' → s = s'
  mono : ∀ t s l, l ≠ [] → κ' t s < κ' t (s ++ l)
  share : ∀ t t' s, (∀ e ∈ s, e.1 = 0) → κ' t s = κ' t' s
def WellFormed (G : SenderStrategy Θ) : Prop :=
  ∀ t hs D, G.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
noncomputable def genLex (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) : LexData Θ K p where
  κ P := R.κ' P.t (devs G P)
  w P := playLaw E p (forced G (devs G P)) P
  pos P hP := playLaw_forced_ne_zero E p G P hP
  fin k := by
    by_cases hk : ∃ P0, P0 ∈ feasibleSet p ∧ R.κ' P0.t (devs G P0) = k
    · obtain ⟨P0, -, hP0⟩ := hk
      refine ne_top_of_le_ne_top (b := ∑' P, playLaw E p (forced G (devs G P0)) P) ?_ ?_
      · rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
      · refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}
        · rw [Set.indicator_of_mem hP]
          have := R.inj _ _ _ _ (hP.2.trans hP0.symm)
          rw [this]
        · rw [Set.indicator_of_notMem hP]; exact bot_le
    · have : ∀ P, ({P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}).indicator
          (fun P => playLaw E p (forced G (devs G P)) P) P = 0 := by
        intro P
        exact Set.indicator_of_notMem (s := {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k})
          (fun hP => hk ⟨P, hP⟩) _
      simp only [this, tsum_zero]; exact ENNReal.zero_ne_top
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_S_cls (X : Set (Play Θ)) (t : ℕ) (s : Sig Θ) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) =
      ∑' P, (X ∩ (genLex E p G R).cls (R.κ' t s)).indicator
        (fun P => playLaw E p (forced G s) P) P := by
  unfold LexData.S
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ X ∩ (genLex E p G R).cls (R.κ' t s)
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    have := R.inj _ _ _ _ hP.2.2
    simp only [genLex, this]
  · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]
theorem pathProb_eq_zero_of (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∃ x ∈ h, x.1 θ x.2 = 0) → pathProb G θ t h = 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ ⟨x, hx, hx0⟩
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      simp [pathProb, stepProb, hx0]
    · rw [pathProb_append _ θ t h hh y]
      rcases List.mem_append.1 hx with hx | hx
      · rw [ih hh ⟨x, hx, hx0⟩]; simp
      · simp only [List.mem_singleton] at hx; subst hx; rw [hx0, mul_zero]
theorem nodeLaw_mem' (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) {P : Play Θ}
    (hP : nodeLaw G θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support G θ t h hP
  obtain ⟨hpre, hl, hpos'⟩ := addRun_support G θ t _ h P.hs hadd
  refine ⟨⟨by rw [ht]; exact hpt, fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre)),
    by rw [ht]; omega, fun x hx => hθ ▸ hpos' hpos x hx, hwf _ _ _ hdisc⟩, hθ, ht, hpre⟩
theorem sum_node_nodeLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) :
    ∑' P, (nodeSet p θ t h).indicator (nodeLaw G θ t h) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact nodeLaw_mem' p G hwf hne hlen hpt hpos ((PMF.mem_support_iff _ _).1 hP)
theorem genLex_S_sub_node {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ nodeSet p θ t h) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      ∑' P, X.indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P := by
  rw [genLex_S_cls]
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · rw [Set.indicator_of_mem hPX]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from fun h' => hPc h'.2)]
      by_contra hc
      obtain ⟨hF, hθ, ht, hpre⟩ := hX hPX
      have hd := devs_of_support E p G θ t h hne hlen P hθ ht hpre (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
      from fun h' => hPX h'.1), Set.indicator_of_notMem hPX]
theorem sum_node_playLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    ∑' P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  have hpt : ∀ P ∈ nodeSet p θ t h, playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * nodeLaw G θ t h P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2, nodeLaw_forced_prefix]
  have : ∀ P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (nodeSet p θ t h).indicator (nodeLaw G θ t h) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf hne hlen hpt0 hpos, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t h hne hpos]
    simp
theorem genLex_S_node (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    (genLex E p G R).S (nodeSet p θ t h ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  rw [genLex_S_sub_node E p G R hne hlen _ subset_rfl, sum_node_playLaw E p G hwf hne hlen]
theorem genLex_S_child (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t) (x : Experiment Θ × ℕ) :
    (genLex E p G R).S (nodeSet p θ t (h ++ [x]) ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) := by
  have hsub : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
  rw [genLex_S_sub_node E p G R hne (by omega) _ hsub]
  have hpt : ∀ P ∈ nodeSet p θ t (h ++ [x]), playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) * nodeLaw G θ t (h ++ [x]) P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1
      ((List.prefix_append h [x]).trans hP.2.2.2), nodeLaw_forced_prefix,
      nodeLaw_child G θ t h hlen x P hP.2.1 hP.2.2.1 hP.2.2.2]
    ring
  have : ∀ P, (nodeSet p θ t (h ++ [x])).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) *
        (nodeSet p θ t (h ++ [x])).indicator (nodeLaw G θ t (h ++ [x])) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t (h ++ [x])
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ y ∈ h ++ [x], y.1 θ y.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf (by simp) (by simp; omega) hpt0 hpos, mul_one]
  · push_neg at hpos
    obtain ⟨y, hy, hy0⟩ := hpos
    rcases List.mem_append.1 hy with hy | hy
    · rw [pathProb_eq_zero_of _ θ t h hne ⟨y, hy, hy0⟩]; simp
    · simp only [List.mem_singleton] at hy; subst hy; rw [hy0]; simp
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem ennreal_mul_div_self {a b : ENNReal} (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).2 rfl).symm
theorem forced_nil (G : SenderStrategy Θ) : forced G [] = G := by
  cases G
  simp [forced]
theorem stepProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb]
  | cons y ys ih =>
    intro pre
    simp only [stepProb]
    calc G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact ih _
      _ = 1 := by simp
theorem pathProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≤ 1 := by
  cases h with
  | nil => simp [pathProb]
  | cons x0 r =>
    simp only [pathProb]
    calc G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact stepProb_le_one _ _ _ _ _
      _ = 1 := by simp
theorem pathProb_ne_top (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one G θ t h)
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_nu_eq (B C : Set (Play Θ)) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu B C =
      (genLex E p G R).S (B ∩ C ∩ (genLex E p G R).cls (R.κ' t s)) /
        (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) := by
  have hex : ∃ P, P ∈ B ∩ (genLex E p G R).cls (R.κ' t s) := by
    by_contra hc
    push_neg at hc
    apply hS
    unfold LexData.S
    exact ENNReal.tsum_eq_zero.2 fun P => Set.indicator_of_notMem (hc P) _
  obtain ⟨P, hPB, hPc⟩ := hex
  have hB : (B ∩ feasibleSet p).Nonempty := ⟨P, hPB, hPc.1⟩
  have hkey : (genLex E p G R).key B hB = R.κ' t s := by
    apply LexData.key_eq
    · exact ⟨P, ⟨hPB, hPc.1⟩, hPc.2⟩
    · intro Q hQ
      obtain ⟨l, hl, hk⟩ := hmin Q hQ
      show R.κ' t s ≤ R.κ' Q.t (devs G Q)
      rw [hl, ← hk]
      rcases eq_or_ne l [] with h0 | h0
      · rw [h0, List.append_nil]
      · exact (R.mono _ _ _ h0).le
  rw [LexData.nu_eq _ B C hB, hkey]
theorem node_hmin {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    ∀ P ∈ nodeSet p θ t h ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
  intro P hP
  obtain ⟨⟨hF, hθ, ht, ys, hys⟩, -⟩ := hP
  refine ⟨expDevs G t h ys ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D, ?_, by rw [ht]⟩
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne]
  simp only [List.append_assoc]
theorem node_W_ne_zero {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hN : (nodeSet p θ t h).Nonempty) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  refine mul_ne_zero (mul_ne_zero (E.prior_pos θ) (hQt ▸ hQF.1)) ?_
  have := pathProb_forced_ne_zero G θ t h hne
    (fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)) [] (by simp)
  rwa [List.append_nil] at this
theorem node_W_ne_top {θ : Θ} {t : ℕ} {h : Hist Θ} :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (pathProb_ne_top _ _ _ _)
theorem genLex_exp (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      G.next t h (some σ) * σ θ s := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hsub : nodeSet p θ t h ∩ nodeSet p θ t (h ++ [(σ, s)]) = nodeSet p θ t (h ++ [(σ, s)]) :=
    Set.inter_eq_right.2
      (fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h _).trans hQ.2.2.2⟩)
  rw [hsub, genLex_S_child E p G R hwf hne hlen, hS]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)
theorem tsum_discSet {θ : Θ} {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0) (f : Finset ℕ → ENNReal)
    (hf : ∀ D, f D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∑' P, (discSet p θ t hs).indicator (fun P => f P.D) P = ∑' D, f D := by
  let g : Finset ℕ → Play Θ := fun D => ⟨θ, t, hs, D⟩
  have hg : Function.Injective g := fun D D' h => by simp only [g, Play.mk.injEq] at h; exact h.2.2.2
  rw [← hg.tsum_eq]
  · refine tsum_congr fun D => ?_
    by_cases hD : D ⊆ Finset.Icc 1 (hs.length - 1)
    · rw [Set.indicator_of_mem (show g D ∈ discSet p θ t hs from
        ⟨⟨hpt, hne, hlen, hpos, hD⟩, rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show g D ∉ discSet p θ t hs from fun h' => hD h'.1.2.2.2.2)]
      by_contra hc
      exact hD (hf D (Ne.symm hc))
  · intro P hP
    have hPm : P ∈ discSet p θ t hs := by
      by_contra hc; exact hP (Set.indicator_of_notMem hc _)
    obtain ⟨-, hθ, ht, hhs⟩ := hPm
    refine ⟨P.D, ?_⟩
    obtain ⟨θ', t', hs', D'⟩ := P
    simp only at hθ ht hhs
    simp [g, hθ, ht, hhs]
theorem genLex_stop (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (discSet p θ t h) = G.next t h none := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hdsub : discSet p θ t h ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, by rw [hQ.2.2.2]⟩
  rw [Set.inter_eq_right.2 hdsub, genLex_S_sub_node E p G R hne (by omega) _ hdsub, hS]
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  have heq : ∀ P, (discSet p θ t h).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * G.next t h none *
        (discSet p θ t h).indicator (fun P => G.disclose t h P.D) P := by
    intro P
    by_cases hP : P ∈ discSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP,
        playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1 (by rw [hP.2.2.2]),
        nodeLaw_forced_prefix, nodeLaw_stop G θ t h hlen P hP.2.1 hP.2.2.1 hP.2.2.2]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [heq]
  rw [ENNReal.tsum_mul_left, tsum_discSet p hpt hne (by omega) hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem prefDevs_single (t : ℕ) (x0 : Experiment Θ × ℕ) :
    prefDevs G t [x0] = if G.init x0.1 = 0 then [(0, SAct.exp x0.1 x0.2)] else [] := by
  simp [prefDevs, expDevs]
theorem pathProb_single (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) :
    pathProb G θ t [x0] = G.init x0.1 * x0.1 θ x0.2 := by
  simp [pathProb, stepProb]
theorem playLaw_support (hwf : WellFormed G) (P : Play Θ) (hP : playLaw E p G P ≠ 0) :
    P ∈ feasibleSet p ∧ devs G P = [] := by
  have hP' := hP
  rw [playLaw_apply] at hP'
  have hpt : p P.t ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  have hfh : G.fullHistLaw P.θ P.t P.hs ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  cases hhs : P.hs with
  | nil => rw [hhs, fullHistLaw_nil] at hfh; exact absurd rfl hfh
  | cons x0 r =>
    rw [hhs, fullHistLaw_cons] at hfh
    have hinit : G.init x0.1 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hnat : x0.1 P.θ x0.2 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hpre : [x0] <+: P.hs := by rw [hhs]; exact List.prefix_cons_inj x0 |>.2 (List.nil_prefix)
    have hlen : [x0].length ≤ P.t + 1 := by simp
    have hpd : prefDevs G P.t [x0] = [] := by rw [prefDevs_single]; simp [hinit]
    have hPL : playLaw E p (forced G (prefDevs G P.t [x0])) P ≠ 0 := by rw [hpd, forced_nil]; exact hP
    have hdev := devs_of_support E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre hPL
    rw [playLaw_node E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre] at hP
    have hN : nodeLaw G P.θ P.t [x0] P ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
    have hmem := nodeLaw_mem' p G hwf (by simp) hlen hpt
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnat) hN
    exact ⟨hmem.1, hdev.trans hpd⟩
theorem sum_feasible_playLaw (hwf : WellFormed G) :
    ∑' P, (feasibleSet p).indicator (playLaw E p G) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact (playLaw_support E p G hwf P ((PMF.mem_support_iff _ _).1 hP)).1
theorem sum_theta_t_playLaw (θ : Θ) (t : ℕ) :
    ∑' P, {P : Play Θ | P.θ = θ ∧ P.t = t}.indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← PMF.toOuterMeasure_apply]
  unfold playLaw
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single θ]
  · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single t]
    · congr 1
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 ?_, mul_one]
      intro P hP
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ⟨rfl, rfl⟩
    · intro t' ht'
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
      rw [Set.disjoint_left]
      intro P hP hPS
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ht' hPS.2
  · intro θ' hθ'
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
    rw [Set.disjoint_left]
    intro P hP hPS
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
    obtain ⟨t', -, hs, -, D, -, rfl⟩ := hP
    exact hθ' hPS.1
theorem sum_root_node (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    ∑' P, (nodeSet p θ t []).indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← sum_theta_t_playLaw E p G θ t]
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ nodeSet p θ t []
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
      from ⟨hP.2.1, hP.2.2.1⟩)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hS : P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
    · rw [Set.indicator_of_mem hS]
      by_contra hc
      exact hP ⟨(playLaw_support E p G hwf P (Ne.symm hc)).1, hS.1, hS.2, List.nil_prefix⟩
    · rw [Set.indicator_of_notMem hS]
theorem genLex_S_root (hwf : WellFormed G) (t : ℕ) (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) :
    (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t [])) =
      ∑' P, B.indicator (playLaw E p G) P := by
  rw [genLex_S_cls, forced_nil]
  refine tsum_congr fun P => ?_
  by_cases hPB : P ∈ B
  · rw [Set.indicator_of_mem hPB]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t [])
    · rw [Set.indicator_of_mem (show P ∈ B ∩ (genLex E p G R).cls (R.κ' t []) from ⟨hPB, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
        fun h' => hPc h'.2)]
      by_contra hc
      have hs := (playLaw_support E p G hwf P (Ne.symm hc)).2
      exact hPc ⟨hB hPB, by
        show R.κ' P.t (devs G P) = _
        rw [hs]; exact R.share _ _ _ (by simp)⟩
  · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
      fun h' => hPB h'.1), Set.indicator_of_notMem hPB]
theorem root_hmin (B : Set (Play Θ)) (t : ℕ) :
    ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = [] ++ l ∧ R.κ' P.t [] = R.κ' t [] :=
  fun P _ => ⟨devs G P, rfl, R.share _ _ _ (by simp)⟩
theorem genLex_root (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    (genLex E p G R).nu (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t := by
  have hS1 := genLex_S_root E p G R hwf t (feasibleSet p) subset_rfl
  rw [sum_feasible_playLaw E p G hwf] at hS1
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact one_ne_zero), hS1,
    div_one, show feasibleSet p ∩ nodeSet p θ t [] = nodeSet p θ t [] from
      Set.inter_eq_right.2 (fun P hP => hP.1),
    genLex_S_root E p G R hwf t _ (fun P hP => hP.1), sum_root_node E p G hwf]
theorem genLex_init (hwf : WellFormed G) (θ : Θ) (t : ℕ) (σ₀ : Experiment Θ) (s₀ : ℕ)
    (hN : (nodeSet p θ t []).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = G.init σ₀ * σ₀ θ s₀ := by
  obtain ⟨Q, hQF, hQθ, hQt, -⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hS1 := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at hS1
  have hW : E.prior θ * p t ≠ 0 := mul_ne_zero (E.prior_pos θ) hpt
  have hWt : E.prior θ * p t ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact hW), hS1]
  have hsub : nodeSet p θ t [] ∩ nodeSet p θ t [(σ₀, s₀)] = nodeSet p θ t [(σ₀, s₀)] :=
    Set.inter_eq_right.2 (fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩)
  rw [hsub]
  by_cases hinit : G.init σ₀ = 0
  · have h0 : nodeSet p θ t [(σ₀, s₀)] ∩ (genLex E p G R).cls (R.κ' t []) = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP hPc
      have hd := R.inj _ _ _ _ hPc.2
      obtain ⟨-, -, ht, ys, hys⟩ := hP
      unfold devs at hd
      rw [← hys, List.singleton_append, ← List.singleton_append,
        prefDevs_append G _ [(σ₀, s₀)] ys (by simp), prefDevs_single] at hd
      simp [hinit] at hd
    rw [LexData.S_empty_of _ h0, hinit, zero_mul, ENNReal.zero_div]
  · have hpd : prefDevs G t [(σ₀, s₀)] = [] := by rw [prefDevs_single]; simp [hinit]
    have hS2 := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
    rw [hpd, forced_nil, pathProb_single] at hS2
    rw [hS2]
    exact ennreal_mul_div_self hW hWt
theorem playLaw_at_disc (s : Sig Θ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = hs) :
    playLaw E p (forced G s) P = E.prior θ * p t * pathProb (forced G s) θ t hs *
      (if hs.length ≤ t then (forced G s).next t hs none else 1) *
      (forced G s).disclose t hs P.D := by
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])]
  split_ifs with hl
  · rw [nodeLaw_stop _ θ t hs hl P hθ ht hP]; ring
  · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP]; ring
theorem stopF_ne_zero (t : ℕ) (hs : Hist Θ) (l : Sig Θ) (hl : ∀ e ∈ l, ∀ σ o, e ≠ (hs.length, SAct.exp σ o))
    (hl' : ∀ e ∈ l, e ≠ (hs.length, SAct.stop)) :
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs ++ l)).next t hs none
      else 1) ≠ 0 := by
  split_ifs with hlen
  · have hpre := prefDevs_pos G t hs
    have hnoexp : ∀ σ o, (hs.length, SAct.exp σ o) ∉ prefDevs G t hs ++ stopDevs G t hs ++ l := by
      intro σ o hσ
      simp only [List.mem_append] at hσ
      rcases hσ with (h1 | h1) | h1
      · have := hpre _ h1; simp at this
      · simp [stopDevs] at h1
      · exact hl _ h1 σ o rfl
    by_cases hn : G.next t hs none = 0
    · rw [forced_next_stop G _ t hs ?_ hnoexp]
      · simp
      · simp [stopDevs, hn, hlen]
    · rw [forced_next_nostop G _ t hs ?_ hnoexp]
      · exact hn
      · intro h1
        simp only [List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs, hn] at h1
        · exact hl' _ h1 rfl
  · exact one_ne_zero
theorem disc_hmin (θ : Θ) (t : ℕ) (hs : Hist Θ) :
    ∀ P ∈ discSet p θ t hs ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t hs ++ stopDevs G t hs) ++ l ∧
        R.κ' P.t (prefDevs G t hs ++ stopDevs G t hs) =
          R.κ' t (prefDevs G t hs ++ stopDevs G t hs) := by
  intro P hP
  obtain ⟨⟨-, -, ht, hhs⟩, -⟩ := hP
  exact ⟨discDevs G t hs P.D, by unfold devs; rw [ht, hhs], by rw [ht]⟩
theorem genLex_S_disc (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ discSet p θ t hs) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      ∑' P, X.indicator (fun P => E.prior θ * p t *
        pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
        (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none
          else 1) * G.disclose t hs P.D) P := by
  rw [genLex_S_cls]
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs = G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    have hpre := prefDevs_pos G t hs
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · obtain ⟨hF, hθ, ht, hP⟩ := hX hPX
    rw [Set.indicator_of_mem hPX]
    rw [← hfd, ← playLaw_at_disc E p G _ θ t hs hne hlen P hθ ht hP]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ _ from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPc h'.2)]
      by_contra hc
      have hd := devs_of_support_disc E p G θ t hs hne hlen P hθ ht hP (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPX h'.1),
      Set.indicator_of_notMem hPX]
theorem genLex_disc (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hN : (discSet p θ t hs).Nonempty) :
    (genLex E p G R).nu (discSet p θ t hs) (leafSet p θ t hs D) = G.disclose t hs D := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hlen : hs.length ≤ t + 1 := hQhs ▸ hQt ▸ hQF.2.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set W := E.prior θ * p t * pathProb (forced G s1) θ t hs *
    (if hs.length ≤ t then (forced G s1).next t hs none else 1) with hWdef
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
    · have := pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
        intro e he; simp [stopDevs] at he; rw [he.2])
      exact this
    · have := stopF_ne_zero G t hs [] (by simp) (by simp)
      simpa using this
  have hWt : W ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (pathProb_ne_top _ _ _ _)) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.one_ne_top
  have hS1 := genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl
  have hsum : ∀ X : Set (Play Θ), X ⊆ discSet p θ t hs →
      ∑' P, X.indicator (fun P => W * G.disclose t hs P.D) P =
        W * ∑' P, X.indicator (fun P => G.disclose t hs P.D) P := by
    intro X _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  rw [hsum _ subset_rfl, tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one] at hS1
  rw [genLex_nu_eq E p G R _ _ t s1 (disc_hmin p G R θ t hs) (by rw [hS1]; exact hW0), hS1]
  have hleaf : discSet p θ t hs ∩ leafSet p θ t hs D ⊆ discSet p θ t hs := Set.inter_subset_left
  rw [genLex_S_disc E p G R θ t hs hne hlen _ hleaf, hsum _ hleaf]
  have : ∑' P, (discSet p θ t hs ∩ leafSet p θ t hs D).indicator
      (fun P => G.disclose t hs P.D) P =
      ∑' P, (discSet p θ t hs).indicator
        (fun P => if P.D = D then G.disclose t hs P.D else 0) P := by
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP]
      by_cases hD : P.D = D
      · rw [if_pos hD, Set.indicator_of_mem (show P ∈ discSet p θ t hs ∩ leafSet p θ t hs D from
          ⟨hP, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hD⟩)]
      · rw [if_neg hD, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ leafSet p θ t hs D
          from fun h' => hD h'.2.2.2.2.2)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ _
        from fun h' => hP h'.1)]
  rw [this, tsum_discSet p hpt hne hlen hpos (fun D' => if D' = D then G.disclose t hs D' else 0) (by
    intro D' hD'
    split_ifs at hD' with h1
    · exact hwf _ _ _ hD'
    · exact absurd rfl hD')]
  rw [tsum_ite_eq]
  exact ennreal_mul_div_self hW0 hWt
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem oddsCond_of {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy a b a' b' : ENNReal} (h1 : ν (X ∪ Y) X = a / (a + b)) (h2 : ν (X ∪ Y) Y = b / (a + b))
    (h3 : ν (X' ∪ Y') X' = a' / (a' + b')) (h4 : ν (X' ∪ Y') Y' = b' / (a' + b'))
    (hc : a' * qy * b = b' * qx * a) : OddsCond ν X Y X' Y' qx qy := by
  unfold OddsCond
  rw [h1, h2, h3, h4]
  simp only [div_eq_mul_inv]
  calc a' * (a' + b')⁻¹ * qy * (b * (a + b)⁻¹)
      = (a' * qy * b) * ((a' + b')⁻¹ * (a + b)⁻¹) := by ring
    _ = (b' * qx * a) * ((a' + b')⁻¹ * (a + b)⁻¹) := by rw [hc]
    _ = b' * (a' + b')⁻¹ * qx * (a * (a + b)⁻¹) := by ring
theorem oddsCond_self (ν : ConditionalLaw (Play Θ)) (X X' : Set (Play Θ)) (q : ENNReal) :
    OddsCond ν X X X' X' q q := rfl
theorem pathProb_cross (G G' : SenderStrategy Θ) (θ θ' : Θ) (t : ℕ) :
    ∀ h : Hist Θ, pathProb G θ t h * pathProb G' θ' t h =
      pathProb G θ' t h * pathProb G' θ t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp [pathProb]
  | append_singleton h y ih =>
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb_single]
      ring
    · rw [pathProb_append _ θ t h hh, pathProb_append _ θ' t h hh, pathProb_append _ θ' t h hh,
        pathProb_append _ θ t h hh]
      calc pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 *
            (pathProb G' θ' t h * G'.next t h (some y.1) * y.1 θ' y.2)
          = (pathProb G θ t h * pathProb G' θ' t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by ring
        _ = (pathProb G θ' t h * pathProb G' θ t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by
            rw [ih]
        _ = _ := by ring
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_S_union (X Y C : Set (Play Θ)) (hXY : Disjoint X Y) :
    (genLex E p G R).S ((X ∪ Y) ∩ C) = (genLex E p G R).S (X ∩ C) + (genLex E p G R).S (Y ∩ C) := by
  unfold LexData.S
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun P => ?_
  rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
  exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hXY
theorem nu_of_empty (B C : Set (Play Θ)) (hB : ¬ (B ∩ feasibleSet p).Nonempty) :
    (genLex E p G R).nu B C = 0 := by
  unfold LexData.nu; rw [dif_neg hB]
theorem genLex_pair (X Y : Set (Play Θ)) (hXY : Disjoint X Y) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
      (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu (X ∪ Y) X = (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) ∧
    (genLex E p G R).nu (X ∪ Y) Y = (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) := by
  have hU := genLex_S_union E p G R X Y ((genLex E p G R).cls (R.κ' t s)) hXY
  rw [← hU] at hS
  rw [genLex_nu_eq E p G R _ _ t s hmin hS, genLex_nu_eq E p G R _ _ t s hmin hS, hU,
    Set.inter_eq_right.2 Set.subset_union_left, Set.inter_eq_right.2 Set.subset_union_right]
  exact ⟨rfl, rfl⟩
theorem genLex_odds (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) (hXY : Disjoint X Y)
    (hXY' : Disjoint X' Y') (t t' : ℕ) (s s' : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hmin' : ∀ P ∈ (X' ∪ Y') ∩ feasibleSet p, ∃ l, devs G P = s' ++ l ∧ R.κ' P.t s' = R.κ' t' s')
    (a b a' b' : ENNReal)
    (ha : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) = a)
    (hb : (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) = b)
    (ha' : (genLex E p G R).S (X' ∩ (genLex E p G R).cls (R.κ' t' s')) = a')
    (hb' : (genLex E p G R).S (Y' ∩ (genLex E p G R).cls (R.κ' t' s')) = b')
    (hne : ((X ∪ Y) ∩ feasibleSet p).Nonempty → a + b ≠ 0)
    (hne' : ((X' ∪ Y') ∩ feasibleSet p).Nonempty → a' + b' ≠ 0)
    (hc : a' * qy * b = b' * qx * a) : OddsCond (genLex E p G R).nu X Y X' Y' qx qy := by
  by_cases h1 : ((X ∪ Y) ∩ feasibleSet p).Nonempty
  · by_cases h2 : ((X' ∪ Y') ∩ feasibleSet p).Nonempty
    · obtain ⟨e1, e2⟩ := genLex_pair E p G R X Y hXY t s hmin (by rw [ha, hb]; exact hne h1)
      have hS' := hne' h2
      rw [← ha', ← hb'] at hS'
      obtain ⟨e3, e4⟩ := genLex_pair E p G R X' Y' hXY' t' s' hmin' hS'
      rw [ha, hb] at e1 e2
      rw [ha', hb'] at e3 e4
      exact oddsCond_of e1 e2 e3 e4 hc
    · unfold OddsCond
      rw [nu_of_empty E p G R _ _ h2, nu_of_empty E p G R _ _ h2]
      simp
  · unfold OddsCond
    rw [nu_of_empty E p G R _ _ h1, nu_of_empty E p G R _ _ h1]
    simp
theorem node_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (h h' : Hist Θ) :
    Disjoint (nodeSet p θ t h) (nodeSet p θ' t h') :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)
theorem nodeW_of_mem {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) {P : Play Θ}
    (hP : P ∈ nodeSet p θ t h) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 :=
  node_W_ne_zero E p G hne ⟨P, hP⟩
theorem genLex_odds_exp (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ)
    (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h)
      (nodeSet p θ t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s) := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hne' : h ++ [(σ, s)] ≠ [] := by simp
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (nodeSet p θ t (h ++ [(σ, s)]) ∪ nodeSet p θ' t (h ++ [(σ, s)])) ∩
      feasibleSet p, ∃ l, devs G P = prefDevs G t (h ++ [(σ, s)]) ++ l ∧
        R.κ' P.t (prefDevs G t (h ++ [(σ, s)])) = R.κ' t (prefDevs G t (h ++ [(σ, s)])) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (node_disjoint p hθ t _ _) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).2
  · rw [pathProb_append _ θ t h hne, pathProb_append _ θ' t h hne]
    dsimp only
    have hc := pathProb_cross (forced G (prefDevs G t (h ++ [(σ, s)])))
      (forced G (prefDevs G t h)) θ θ' t h
    set n := (forced G (prefDevs G t (h ++ [(σ, s)]))).next t h (some σ)
    calc E.prior θ * p t * (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h * n * σ θ s) *
          σ θ' s * (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
universe u
variable {Θ : Type u} {A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
noncomputable def discW (θ : Θ) (t : ℕ) (hs : Hist Θ) : ENNReal :=
  E.prior θ * p t * pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none else 1)
theorem genLex_S_disc_full (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) :
    (genLex E p G R).S (discSet p θ t hs ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      discW E p G θ t hs := by
  rw [genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl]
  have hsum : ∑' P, (discSet p θ t hs).indicator (fun P => discW E p G θ t hs *
      G.disclose t hs P.D) P = discW E p G θ t hs *
        ∑' P, (discSet p θ t hs).indicator (fun P => G.disclose t hs P.D) P := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  unfold discW at hsum ⊢
  rw [hsum]
  by_cases hpt : p t = 0
  · simp [hpt]
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · rw [tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD), PMF.tsum_coe, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t hs hne hpos]
    simp
theorem discW_ne_zero (θ : Θ) (t : ℕ) (hs : Hist Θ) (hN : (discSet p θ t hs).Nonempty) :
    discW E p G θ t hs ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
  · exact pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
      intro e he; simp [stopDevs] at he; rw [he.2])
  · have := stopF_ne_zero G t hs [] (by simp) (by simp)
    simpa using this
theorem disc_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (hs : Hist Θ) :
    Disjoint (discSet p θ t hs) (discSet p θ' t hs) :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)
theorem genLex_odds_stop (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h)
      (discSet p θ' t h) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (discSet p θ t h ∪ discSet p θ' t h) ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t h ++ stopDevs G t h) ++ l ∧
        R.κ' P.t (prefDevs G t h ++ stopDevs G t h) = R.κ' t (prefDevs G t h ++ stopDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t h P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t h P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (disc_disjoint p hθ t h) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_disc_full E p G R hwf θ t h hne (by omega))
    (genLex_S_disc_full E p G R hwf θ' t h hne (by omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t h ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t h ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · unfold discW
    have hc := pathProb_cross (forced G (prefDevs G t h ++ stopDevs G t h))
      (forced G (prefDevs G t h)) θ θ' t h
    set F := (if h.length ≤ t then (forced G (prefDevs G t h ++ stopDevs G t h)).next t h none
      else 1)
    calc E.prior θ * p t * pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h * F * 1 *
          (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring
theorem genLex_odds_disc (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    OddsCond (genLex E p G R).nu (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  by_cases hok : hs ≠ [] ∧ hs.length ≤ t + 1
  swap
  · have h0 : ¬ ((discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p).Nonempty := by
      rintro ⟨P, hP | hP, hF⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
    unfold OddsCond
    rw [nu_of_empty E p G R _ _ h0, nu_of_empty E p G R _ _ h0]
    simp
  obtain ⟨hne, hlen⟩ := hok
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set s2 := s1 ++ discDevs G t hs D
  have hmin : ∀ P ∈ (discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p, ∃ l,
      devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t hs P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t hs P ⟨hP, hF⟩
  have hdevs : ∀ θ'' P, P ∈ leafSet p θ'' t hs D → devs G P = s2 := by
    intro θ'' P hP
    obtain ⟨-, -, ht, hhs, hD⟩ := hP
    unfold devs; rw [ht, hhs, hD]
  have hmin' : ∀ P ∈ (leafSet p θ t hs D ∪ leafSet p θ' t hs D) ∩ feasibleSet p, ∃ l,
      devs G P = s2 ++ l ∧ R.κ' P.t s2 = R.κ' t s2 := by
    rintro P ⟨hP | hP, hF⟩
    · exact ⟨[], by rw [hdevs θ P hP, List.append_nil], by rw [hP.2.2.1]⟩
    · exact ⟨[], by rw [hdevs θ' P hP, List.append_nil], by rw [hP.2.2.1]⟩
  have hleafS : ∀ θ'', (genLex E p G R).S (leafSet p θ'' t hs D ∩
      (genLex E p G R).cls (R.κ' t s2)) =
      ∑' P, (leafSet p θ'' t hs D).indicator (fun P => playLaw E p (forced G s2) P) P := by
    intro θ''
    rw [genLex_S_cls]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ leafSet p θ'' t hs D
    · have hc : P ∈ (genLex E p G R).cls (R.κ' t s2) :=
        ⟨hP.1, by show R.κ' P.t (devs G P) = _; rw [hdevs θ'' P hP, hP.2.2.1]⟩
      rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from ⟨hP, hc⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from fun h' => hP h'.1)]
  have hleafV : ∀ θ'' P, P ∈ leafSet p θ'' t hs D →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q =
        playLaw E p (forced G s2) P := by
    intro θ'' P hP
    have hsing : leafSet p θ'' t hs D = {P} := by
      have := leafSet_eq_singleton hP.1
      rw [hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2] at this
      exact this
    rw [hsing, tsum_eq_single P]
    · rw [Set.indicator_of_mem (Set.mem_singleton P)]
    · intro Q hQ
      rw [Set.indicator_of_notMem (by simpa using hQ)]
  have hleaf0 : ∀ θ'', (leafSet p θ'' t hs D) = ∅ →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q = 0 := by
    intro θ'' h0; rw [h0]; simp
  refine genLex_odds E p G R _ _ _ _ _ _ (disc_disjoint p hθ t hs)
    (Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)) t t _ _ hmin hmin'
    _ _ _ _ (genLex_S_disc_full E p G R hwf θ t hs hne hlen)
    (genLex_S_disc_full E p G R hwf θ' t hs hne hlen) (hleafS θ) (hleafS θ') ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t hs ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t hs ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, hF⟩
    · intro h0
      have := (add_eq_zero.1 h0).1
      rw [hleafV θ P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ P hP]; exact this)
    · intro h0
      have := (add_eq_zero.1 h0).2
      rw [hleafV θ' P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ' P hP]; exact this)
  ·
    have hzero : ∀ θ₁ θ₂, (∃ P, P ∈ leafSet p θ₁ t hs D) → leafSet p θ₂ t hs D = ∅ →
        discW E p G θ₂ t hs = 0 := by
      intro θ₁ θ₂ ⟨P, hP⟩ h0
      unfold discW
      have : ∃ x ∈ hs, x.1 θ₂ x.2 = 0 := by
        by_contra hc
        push_neg at hc
        have hm : (⟨θ₂, t, hs, D⟩ : Play Θ) ∈ leafSet p θ₂ t hs D := by
          obtain ⟨hF, -, ht, hhs, hD⟩ := hP
          refine ⟨⟨ht ▸ hF.1, hne, by omega, hc, hhs ▸ hD ▸ hF.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
        rw [h0] at hm; exact hm
      rw [pathProb_eq_zero_of _ θ₂ t hs hne this]
      simp
    by_cases h1 : ∃ P, P ∈ leafSet p θ t hs D
    · by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · obtain ⟨P, hP⟩ := h1
        obtain ⟨P', hP'⟩ := h2
        rw [hleafV θ P hP, hleafV θ' P' hP',
          playLaw_at_disc E p G s2 θ t hs hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2.1,
          playLaw_at_disc E p G s2 θ' t hs hne hlen P' hP'.2.1 hP'.2.2.1 hP'.2.2.2.1,
          hP.2.2.2.2, hP'.2.2.2.2]
        unfold discW
        have hc := pathProb_cross (forced G s2) (forced G s1) θ θ' t hs
        set F2 := (if hs.length ≤ t then (forced G s2).next t hs none else 1)
        set F1 := (if hs.length ≤ t then (forced G s1).next t hs none else 1)
        set d := (forced G s2).disclose t hs D
        calc E.prior θ * p t * pathProb (forced G s2) θ t hs * F2 * d * 1 *
              (E.prior θ' * p t * pathProb (forced G s1) θ' t hs * F1)
            = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ t hs * pathProb (forced G s1) θ' t hs) := by ring
          _ = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ' t hs * pathProb (forced G s1) θ t hs) := by rw [hc]
          _ = _ := by ring
      · push_neg at h2
        have he : leafSet p θ' t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [hleaf0 θ' he, hzero θ θ' h1 he]
        simp
    · push_neg at h1
      have he : leafSet p θ t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h1
      rw [hleaf0 θ he]
      by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · rw [hzero θ' θ h2 he]; simp
      · push_neg at h2
        rw [hleaf0 θ' (Set.eq_empty_iff_forall_notMem.2 h2)]
        simp
theorem genLex_odds_init (hwf : WellFormed G) (θ θ' : Θ) (t t' : ℕ) (σ₀ : Experiment Θ)
    (s₀ : ℕ) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ' t' [])
      (nodeSet p θ t [(σ₀, s₀)]) (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀) := by
  by_cases hθt : θ = θ' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := hθt; exact oddsCond_self _ _ _ _
  have hdis : ∀ h h' : Hist Θ, Disjoint (nodeSet p θ t h) (nodeSet p θ' t' h') :=
    fun h h' => Set.disjoint_left.2 fun P hP hP' =>
      hθt ⟨hP.2.1.symm.trans hP'.2.1, hP.2.2.1.symm.trans hP'.2.2.1⟩
  set s1 := prefDevs G t [(σ₀, s₀)]
  have hs1 : prefDevs G t' [(σ₀, s₀)] = s1 := by simp only [s1, prefDevs_single]
  have hpos0 : ∀ e ∈ s1, e.1 = 0 := by
    intro e he; simp only [s1, prefDevs_single] at he; split_ifs at he <;> simp_all
  have hk1 : R.κ' t' s1 = R.κ' t s1 := R.share _ _ _ hpos0
  have hk0 : R.κ' t' [] = R.κ' t [] := R.share _ _ _ (by simp)
  have hmin' : ∀ P ∈ (nodeSet p θ t [(σ₀, s₀)] ∪ nodeSet p θ' t' [(σ₀, s₀)]) ∩ feasibleSet p,
      ∃ l, devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R (by simp) P ⟨hP, hF⟩
    · obtain ⟨l, hl, hk⟩ := node_hmin p G R (by simp) P ⟨hP, hF⟩
      rw [hs1] at hl hk
      exact ⟨l, hl, hk.trans hk1⟩
  have ha := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at ha
  have hb := genLex_S_root E p G R hwf t' (nodeSet p θ' t' []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf, hk0] at hb
  have ha' := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single] at ha'
  have hb' := genLex_S_node E p G R hwf (θ := θ') (t := t') (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single, hs1, hk1] at hb'
  refine genLex_odds E p G R _ _ _ _ _ _ (hdis _ _) (hdis _ _) t t _ _
    (root_hmin p G R _ t) hmin' _ _ _ _ ha hb ha' hb' ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => mul_ne_zero (E.prior_pos θ) (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).1
    · exact fun h0 => mul_ne_zero (E.prior_pos θ') (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single] at this
      exact this (add_eq_zero.1 h0).1
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single, hs1] at this
      exact this (add_eq_zero.1 h0).2
  · dsimp only
    ring
theorem genLex_isInduced (hwf : WellFormed G) : IsInduced E p G (genLex E p G R).nu where
  root := genLex_root E p G R hwf
  init := genLex_init E p G R hwf
  exp := fun θ t h σ s hne hlen hN => genLex_exp E p G R hwf θ t h σ s hne hlen hN
  stop := fun θ t h hne hlen hN => genLex_stop E p G R hwf θ t h hne hlen hN
  disc := genLex_disc E p G R hwf
  odds_init := genLex_odds_init E p G R hwf
  odds_exp := fun θ θ' t h σ s hne hlen => genLex_odds_exp E p G R hwf θ θ' t h σ s hne hlen
  odds_stop := fun θ θ' t h hne hlen => genLex_odds_stop E p G R hwf θ θ' t h hne hlen
  odds_disc := genLex_odds_disc E p G R hwf
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u v
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
noncomputable def lik (θ : Θ) (h : Hist Θ) : ENNReal := (h.map fun x => x.1 θ x.2).prod
noncomputable def stratStep (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * stratStep G t (pre ++ [y]) ys
noncomputable def stratPath (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * stratStep G t [x0] r
theorem stepProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys = lik θ ys * stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb, stratStep, lik]
  | cons y ys ih =>
    intro pre
    simp only [stepProb, stratStep, ih, lik, List.map_cons, List.prod_cons]
    ring
theorem pathProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h = lik θ h * stratPath G t h := by
  cases h with
  | nil => simp [pathProb, stratPath, lik]
  | cons x0 r =>
    simp only [pathProb, stratPath, stepProb_eq, lik, List.map_cons, List.prod_cons]
    ring
noncomputable def stratF (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratPath G t hs * (if hs.length ≤ t then G.next t hs none else 1) * G.disclose t hs D
theorem playLaw_factor (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : P ∈ feasibleSet p) :
    playLaw E p G P = E.prior P.θ * p P.t * lik P.θ P.hs * stratF G P.t P.hs P.D := by
  rw [playLaw_node E p G P.θ P.t P.hs hP.2.1 hP.2.2.1 P rfl rfl (List.prefix_refl _),
    pathProb_eq, stratF]
  split_ifs with hl
  · rw [nodeLaw_stop G P.θ P.t P.hs hl P rfl rfl rfl]; ring
  · rw [nodeLaw_full G P.θ P.t P.hs (by have := hP.2.2.1; omega) P rfl rfl rfl]; ring
noncomputable def devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  prefDevs G t hs ++ stopDevs G t hs ++ discDevs G t hs D
theorem devs_eq (G : SenderStrategy Θ) (P : Play Θ) : devs G P = devsQ G P.t P.hs P.D := rfl
noncomputable def Fd (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratF (forced G (devsQ G t hs D)) t hs D
def Feas0 (p : PMF ℕ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Prop :=
  p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ D ⊆ Finset.Icc 1 (hs.length - 1)
theorem lik_eq_zero {θ : Θ} {hs : Hist Θ} (h : ¬ ∀ x ∈ hs, x.1 θ x.2 ≠ 0) : lik θ hs = 0 := by
  push_neg at h
  obtain ⟨x, hx, h0⟩ := h
  unfold lik
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨x, hx, h0⟩
theorem tsum_play_theta (f : Play Θ → ENNReal) (θ : Θ) :
    ∑' P, {P : Play Θ | P.θ = θ}.indicator f P =
      ∑' q : ℕ × Hist Θ × Finset ℕ, f ⟨θ, q.1, q.2.1, q.2.2⟩ := by
  let e : Play Θ ≃ Θ × (ℕ × Hist Θ × Finset ℕ) :=
    ⟨fun P => (P.θ, P.t, P.hs, P.D), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun P => rfl, fun q => rfl⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  rw [tsum_eq_single θ]
  · refine tsum_congr fun q => ?_
    rw [Set.indicator_of_mem (show e.symm (θ, q) ∈ {P : Play Θ | P.θ = θ} from rfl)]; rfl
  · intro a ha
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    rw [Set.indicator_of_notMem]
    exact ha
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem genLex_S_theta (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (X : Set (Play Θ)) (T : Set (ℕ × Hist Θ × Finset ℕ)) (θ : Θ) (k : K)
    (hX : ∀ q : ℕ × Hist Θ × Finset ℕ, (∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0) →
      ((⟨θ, q.1, q.2.1, q.2.2⟩ : Play Θ) ∈ X ↔ q ∈ T)) :
    (genLex E p G R).S (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k) =
      E.prior θ * ∑' q : ℕ × Hist Θ × Finset ℕ,
        {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}.indicator
          (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q := by
  unfold LexData.S
  have h1 : ∀ P, (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P =
      {P : Play Θ | P.θ = θ}.indicator
        (fun P => (X ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P) P := by
    intro P
    by_cases hθ : P.θ = θ
    · rw [Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ} from hθ)]
      by_cases hm : P ∈ X ∩ (genLex E p G R).cls k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_inter (Set.mem_inter hm.1 hθ) hm.2)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem]
        exact fun h => hm ⟨h.1.1, h.2⟩
    · rw [Set.indicator_of_notMem (show P ∉ {P : Play Θ | P.θ = θ} from hθ),
        Set.indicator_of_notMem]
      exact fun h => hθ h.1.2
  rw [tsum_congr h1, tsum_play_theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  obtain ⟨t, hs, D⟩ := q
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · have hXq := hX (t, hs, D) hpos
    by_cases hm : (⟨θ, t, hs, D⟩ : Play Θ) ∈ X ∩ (genLex E p G R).cls k
    · rw [Set.indicator_of_mem hm]
      have hF : (⟨θ, t, hs, D⟩ : Play Θ) ∈ feasibleSet p := hm.2.1
      have hk := hm.2.2
      rw [Set.indicator_of_mem]
      · show playLaw E p (forced G (devs G _)) _ = _
        rw [playLaw_factor E p _ _ hF]
        simp only [Fd, devs_eq]; ring
      · exact ⟨hXq.1 hm.1, ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hk⟩
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem, mul_zero]
      rintro ⟨hT, hf, hk⟩
      exact hm ⟨hXq.2 hT, ⟨hf.1, hf.2.1, hf.2.2.1, hpos, hf.2.2.2⟩, hk⟩
  · rw [Set.indicator_of_notMem (fun hm => hpos hm.2.1.2.2.2.1)]
    by_cases hq : (t, hs, D) ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}
    · rw [Set.indicator_of_mem hq]; simp [lik_eq_zero hpos]
    · rw [Set.indicator_of_notMem hq, mul_zero]
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u v
namespace SelectiveDisclosure
namespace InfraR
open Infra
open Play
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem LexData.S_split_theta {p : PMF ℕ} (L : LexData Θ K p) (X : Set (Play Θ)) :
    L.S X = ∑ θ, L.S (X ∩ {P | P.θ = θ}) := by
  unfold LexData.S
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun P => ?_
  rw [Finset.sum_eq_single P.θ]
  · by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ X ∩ {P_1 : Play Θ | P_1.θ = P.θ} from ⟨hP, rfl⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (fun h => hP h.1)]
  · intro θ _ hθ
    exact Set.indicator_of_notMem (fun h => hθ h.2.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h
theorem LexData.recvBelief_eq {p : PMF ℕ} (L : LexData Θ K p) (prior : Θ → ENNReal) (h : Hist Θ)
    (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P)
    (W : Θ → ENNReal)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = prior θ * W θ) (θ : Θ) :
    recvBelief L.nu p h θ = ((prior θ * W θ) / ∑ θ', prior θ' * W θ').toReal := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  unfold recvBelief
  rw [L.nu_eq _ _ hB, L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1),
    hW θ, InfraR.LexData.S_split_theta L (recvInfo p h ∩ L.cls k)]
  congr 2
  refine Finset.sum_congr rfl fun θ' _ => ?_
  rw [← hW θ']
  congr 1
  ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
theorem lik_toReal (θ : Θ) (h : Hist Θ) :
    (lik θ h).toReal = (h.map fun x => ((x.1 θ) x.2).toReal).prod := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons, ENNReal.toReal_mul] at ih ⊢
    rw [ih]
theorem lik_ne_top (θ : Θ) (h : Hist Θ) : lik θ h ≠ ⊤ := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ih
theorem LexData.recvBelief_naive (E : Environment Θ A) {p : PMF ℕ} (L : LexData Θ K p)
    (h : Hist Θ) (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k)
    (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (H : Hist Θ) (c : ENNReal) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = E.prior θ * (lik θ H * c))
    (θ : Θ) : recvBelief L.nu p h θ = naiveBelief E H θ := by
  rw [InfraR.LexData.recvBelief_eq L E.prior h k hk hmin _ hW θ]
  have hfin : ∀ θ, E.prior θ * lik θ H ≠ ⊤ := fun θ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (lik_ne_top θ H)
  have h1 : ∀ θ, E.prior θ * (lik θ H * c) = E.prior θ * lik θ H * c := fun θ => by ring
  simp only [h1]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hc0 hct, ENNReal.toReal_div,
    ENNReal.toReal_sum (fun θ _ => hfin θ)]
  unfold naiveBelief naiveLik
  simp only [ENNReal.toReal_mul, lik_toReal, Environment.π0]
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
inductive SAct (Θ : Type*) where
  | exp (σ : Experiment Θ)
  | stop
  | disc (D : Finset ℕ)
abbrev Sig (Θ : Type*) := List (ℕ × SAct Θ)
noncomputable def stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
noncomputable def pathProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r
theorem addRun_factor (G : SenderStrategy Θ) (θ : Θ) (t m : ℕ) :
    ∀ (ys pre hs : Hist Θ), pre ++ ys <+: hs →
      G.addRun θ t (m + ys.length) pre hs =
        stepProb G θ t pre ys * G.addRun θ t m (pre ++ ys) hs := by
  intro ys
  induction ys with
  | nil => intro pre hs _; simp [stepProb]
  | cons y ys ih =>
    intro pre hs hpre
    have hpre' : pre ++ [y] ++ ys <+: hs := by simpa using hpre
    have h1 : m + (y :: ys).length = (m + ys.length) + 1 := by simp; omega
    rw [h1, addRun_step G θ t (m + ys.length) pre hs y
      ((List.prefix_append (pre ++ [y]) ys).trans hpre'), ih (pre ++ [y]) hs hpre']
    simp only [stepProb, List.append_assoc, List.singleton_append]
    ring
theorem playLaw_node (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs) :
    playLaw E p G P = E.prior θ * p t * pathProb G θ t h * nodeLaw G θ t h P := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨zs, hz⟩ := hpre
  rw [playLaw_apply, nodeLaw_apply G θ t _ P hθ ht, ← hz, List.cons_append, fullHistLaw_cons, hθ, ht]
  have hl : t = (t + 1 - (x0 :: r).length) + r.length := by simp at hlen ⊢; omega
  rw [show (x0 :: (r ++ zs)) = [x0] ++ r ++ zs by simp]
  have hA := addRun_factor G θ t (t + 1 - (x0 :: r).length) r [x0] ([x0] ++ r ++ zs)
    (List.prefix_append _ _)
  rw [← hl] at hA
  rw [hA]
  simp only [pathProb, List.singleton_append]
  ring
theorem nodeLaw_child (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (x : Experiment Θ × ℕ) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hpre : h ++ [x] <+: P.hs) :
    nodeLaw G θ t h P = G.next t h (some x.1) * x.1 θ x.2 * nodeLaw G θ t (h ++ [x]) P := by
  rw [nodeLaw_apply G θ t _ P hθ ht, nodeLaw_apply G θ t _ P hθ ht]
  have : t + 1 - h.length = (t + 1 - (h ++ [x]).length) + 1 := by simp; omega
  rw [this, addRun_step G θ t _ h P.hs x hpre]
  ring
theorem nodeLaw_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.next t h none * G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP]
  have : t + 1 - h.length = (t - h.length) + 1 := by omega
  rw [this, addRun_self]
theorem nodeLaw_full (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP, hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]
theorem addRun_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (n : ℕ)
    (hnext : ∀ h' : Hist Θ, n ≤ h'.length → G.next t h' = G'.next t h') :
    ∀ (m : ℕ) (h : Hist Θ), n ≤ h.length → G.addRun θ t m h = G'.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h _; rfl
  | succ m ih =>
    intro h hh
    simp only [SenderStrategy.addRun]
    rw [hnext h hh]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some σ =>
      simp only
      congr 1
      funext s
      exact ih _ (by simp; omega)
theorem nodeLaw_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hnext : ∀ h' : Hist Θ, h.length ≤ h'.length → G.next t h' = G'.next t h')
    (hdisc : ∀ h' : Hist Θ, h.length ≤ h'.length → G.disclose t h' = G'.disclose t h') :
    nodeLaw G θ t h = nodeLaw G' θ t h := by
  unfold nodeLaw
  rw [addRun_congr G G' θ t h.length hnext _ h le_rfl]
  ext P
  simp only [PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hq : G'.addRun θ t (t + 1 - h.length) h hs = 0
  · simp [hq]
  · rw [hdisc hs (addRun_support G' θ t _ h hs hq).1.length_le]
noncomputable def expDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → Sig Θ
  | _, [] => []
  | pre, y :: ys => (if G.next t pre (some y.1) = 0 then [(pre.length, SAct.exp y.1)] else []) ++
      expDevs G t (pre ++ [y]) ys
noncomputable def prefDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Sig Θ
  | [] => []
  | x0 :: r => (if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else []) ++ expDevs G t [x0] r
noncomputable def stopDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : Sig Θ :=
  if hs.length ≤ t ∧ G.next t hs none = 0 then [(hs.length, SAct.stop)] else []
noncomputable def discDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  if G.disclose t hs D = 0 then [(hs.length, SAct.disc D)] else []
noncomputable def devs (G : SenderStrategy Θ) (P : Play Θ) : Sig Θ :=
  prefDevs G P.t P.hs ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D
theorem expDevs_append (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      expDevs G t pre (ys ++ zs) = expDevs G t pre ys ++ expDevs G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [expDevs]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, expDevs, ih, List.append_assoc, List.singleton_append, List.nil_append]
theorem prefDevs_append (G : SenderStrategy Θ) (t : ℕ) (h zs : Hist Θ) (hne : h ≠ []) :
    prefDevs G t (h ++ zs) = prefDevs G t h ++ expDevs G t h zs := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, prefDevs, expDevs_append, List.append_assoc, List.singleton_append, List.nil_append]
theorem expDevs_nil_of_stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≠ 0 → expDevs G t pre ys = [] := by
  intro ys
  induction ys with
  | nil => intro pre _; rfl
  | cons y ys ih =>
    intro pre hne
    simp only [stepProb, ne_eq, mul_eq_zero, not_or] at hne
    simp only [expDevs, hne.1.1, if_false, List.nil_append]
    exact ih _ hne.2
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
open Classical in
noncomputable def forced (G : SenderStrategy Θ) (s : Sig Θ) : SenderStrategy Θ where
  init := if hx : ∃ σ, (0, SAct.exp σ) ∈ s then PMF.pure hx.choose else G.init
  next t h := if hx : ∃ σ, (h.length, SAct.exp σ) ∈ s then PMF.pure (some hx.choose)
    else if (h.length, SAct.stop) ∈ s then PMF.pure none else G.next t h
  disclose t hs := if hx : ∃ D, (hs.length, SAct.disc D) ∈ s then PMF.pure hx.choose
    else G.disclose t hs
theorem forced_init_of (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 ≠ 0) :
    (forced G s).init = G.init := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨σ, hσ⟩
  exact hs _ hσ rfl
theorem forced_init_exp (G : SenderStrategy Θ) (s : Sig Θ) (σ : Experiment Θ)
    (hmem : (0, SAct.exp σ) ∈ s) (huniq : ∀ e ∈ s, e.1 = 0 → e = (0, SAct.exp σ)) :
    (forced G s).init = PMF.pure σ := by
  simp only [forced]
  have hx : ∃ σ', (0, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]
theorem forced_next_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hs : ∀ e ∈ s, e.1 ≠ h.length) : (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg]
  · intro hm; exact hs _ hm rfl
  · rintro ⟨σ, hσ⟩; exact hs _ hσ rfl
theorem forced_next_exp (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (σ : Experiment Θ) (hmem : (h.length, SAct.exp σ) ∈ s)
    (huniq : ∀ e ∈ s, e.1 = h.length → e = (h.length, SAct.exp σ)) :
    (forced G s).next t h = PMF.pure (some σ) := by
  simp only [forced]
  have hx : ∃ σ', (h.length, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]
theorem forced_next_stop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hmem : (h.length, SAct.stop) ∈ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = PMF.pure none := by
  simp only [forced]
  rw [dif_neg, if_pos hmem]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ
theorem forced_next_nostop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hstop : (h.length, SAct.stop) ∉ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg hstop]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ
theorem forced_disc_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ)
    (hno : ∀ D, (hs.length, SAct.disc D) ∉ s) : (forced G s).disclose t hs = G.disclose t hs := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨D, hD⟩; exact hno D hD
theorem forced_disc_dev (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hmem : (hs.length, SAct.disc D) ∈ s)
    (huniq : ∀ D', (hs.length, SAct.disc D') ∈ s → D' = D) :
    (forced G s).disclose t hs = PMF.pure D := by
  simp only [forced]
  have hx : ∃ D', (hs.length, SAct.disc D') ∈ s := ⟨D, hmem⟩
  rw [dif_pos hx, huniq _ hx.choose_spec]
theorem expDevs_pos (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys,
      pre.length ≤ e.1 ∧ e.1 < pre.length + ys.length := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with h0
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := ih _ e he
      simp at this ⊢; omega
theorem prefDevs_pos (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, e.1 < h.length := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := expDevs_pos G t r [x0] e he
      simp at this ⊢; omega
theorem prefDevs_snoc (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    prefDevs G t (h ++ [y]) = prefDevs G t h ++
      (if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else []) := by
  rw [prefDevs_append G t h [y] hne]
  simp [expDevs]
theorem stepProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ) (y : Experiment Θ × ℕ),
      stepProb G θ t pre (ys ++ [y]) =
        stepProb G θ t pre ys * G.next t (pre ++ ys) (some y.1) * y.1 θ y.2 := by
  intro ys
  induction ys with
  | nil => intro pre y; simp [stepProb]
  | cons z ys ih =>
    intro pre y
    simp only [List.cons_append, stepProb, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring
theorem pathProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    pathProb G θ t (h ++ [y]) = pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, pathProb, stepProb_append, List.singleton_append, List.nil_append]
  ring
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem pathProb_forced_ne_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ l : Sig Θ, (∀ e ∈ l, h.length ≤ e.1) →
      pathProb (forced G (prefDevs G t h ++ l)) θ t h ≠ 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ hpos l hl
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb, stepProb, mul_one]
      have hy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
      refine mul_ne_zero ?_ hy
      simp only [List.nil_append, List.length_singleton] at hl
      by_cases h0 : G.init y.1 = 0
      · have hpd : prefDevs G t [y] = [(0, SAct.exp y.1)] := by simp [prefDevs, expDevs, h0]
        rw [hpd, forced_init_exp G _ y.1 (by simp)]
        · simp
        · intro e he he0
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with he | he
          · exact he
          · have := hl e he; omega
      · have hpd : prefDevs G t [y] = [] := by simp [prefDevs, expDevs, h0]
        rw [hpd, List.nil_append, forced_init_of G l (fun e he => by have := hl e he; omega)]
        exact h0
    · rw [pathProb_append _ θ t h hh y]
      have hpd := prefDevs_snoc G t h hh y
      set B : Sig Θ := if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else [] with hB
      rw [hpd, List.append_assoc]
      have hBl : ∀ e ∈ B ++ l, h.length ≤ e.1 := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hB] at he; split_ifs at he
          · simp only [List.mem_singleton] at he; subst he; exact le_rfl
          · simp at he
        · have := hl e he; simp at this; omega
      refine mul_ne_zero (mul_ne_zero (ih hh (fun x hx => hpos x (by simp [hx])) _ hBl) ?_)
        (hpos y (by simp))
      have hpre := prefDevs_pos G t h
      by_cases hg : G.next t h (some y.1) = 0
      · have hBe : B = [(h.length, SAct.exp y.1)] := by rw [hB, if_pos hg]
        rw [forced_next_exp G _ t h y.1 (by rw [hBe]; simp)]
        · simp
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe] at he
            rcases List.mem_append.1 he with he | he
            · simpa using he
            · have := hl e he; simp at this; omega
      · have hBe : B = [] := by rw [hB, if_neg hg]
        rw [forced_next_of G _ t h]
        · exact hg
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe, List.nil_append] at he
            have := hl e he; simp at this; omega
theorem devs_pos_ge (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    ∀ e ∈ stopDevs G t hs ++ discDevs G t hs D, e.1 = hs.length := by
  intro e he
  simp only [stopDevs, discDevs, List.mem_append] at he
  rcases he with he | he <;> split_ifs at he <;> simp_all
theorem playLaw_forced_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (P : Play Θ) (hP : Feasible p P) : playLaw E p (forced G (devs G P)) P ≠ 0 := by
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  set s := devs G P with hs
  have hs' : s = prefDevs G P.t P.hs ++ (stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [hs, devs, List.append_assoc]
  rw [playLaw_node E p _ P.θ P.t P.hs hne hlen P rfl rfl (List.prefix_refl _)]
  have hpre := prefDevs_pos G P.t P.hs
  have hl := devs_pos_ge G P.t P.hs P.D
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos _) hpt) ?_) ?_
  · rw [hs']
    exact pathProb_forced_ne_zero G P.θ P.t P.hs hne hpos _ (fun e he => (hl e he).ge)
  ·
    have hdisc : (forced G s).disclose P.t P.hs P.D ≠ 0 := by
      by_cases hd : G.disclose P.t P.hs P.D = 0
      · rw [forced_disc_dev G s P.t P.hs P.D]
        · simp
        · rw [hs']; simp [discDevs, hd]
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs] at h1; exact h1.2
      · rw [forced_disc_of]
        · exact hd
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs, hd] at h1
    rcases Nat.lt_or_ge P.hs.length (P.t + 1) with hlt | hge
    · rw [nodeLaw_stop _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      refine mul_ne_zero ?_ hdisc
      have hnoexp : ∀ σ, (P.hs.length, SAct.exp σ) ∉ s := by
        intro σ hσ
        rw [hs'] at hσ
        simp only [List.mem_append] at hσ
        rcases hσ with h1 | h1 | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs] at h1
        · simp [discDevs] at h1
      by_cases hn : G.next P.t P.hs none = 0
      · rw [forced_next_stop G s P.t P.hs ?_ hnoexp]
        · simp
        · rw [hs']; simp [stopDevs, hn]; omega
      · rw [forced_next_nostop G s P.t P.hs ?_ hnoexp]
        · exact hn
        · intro h1
          rw [hs'] at h1
          simp only [List.mem_append] at h1
          rcases h1 with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs, hn] at h1
          · simp [discDevs] at h1
    · rw [nodeLaw_full _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      exact hdisc
theorem nodeLaw_forced_prefix (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeLaw (forced G (prefDevs G t h)) θ t h = nodeLaw G θ t h := by
  have hpre := prefDevs_pos G t h
  apply nodeLaw_congr
  · intro h' hh'
    exact forced_next_of G _ t h' (fun e he he' => by have := hpre e he; omega)
  · intro h' hh'
    exact forced_disc_of G _ t h' (fun D hD => by have := hpre _ hD; simp at this; omega)
theorem devs_of_support (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs)
    (hPL : playLaw E p (forced G (prefDevs G t h)) P ≠ 0) : devs G P = prefDevs G t h := by
  rw [playLaw_node E p _ θ t h hne hlen P hθ ht hpre, nodeLaw_forced_prefix] at hPL
  have hN : nodeLaw G θ t h P ≠ 0 := fun h0 => hPL (by rw [h0, mul_zero])
  rw [nodeLaw_apply G θ t h P hθ ht] at hN
  have hA : G.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 := fun h0 => hN (by rw [h0, zero_mul])
  have hDd : G.disclose t P.hs P.D ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  obtain ⟨ys, hys⟩ := hpre
  have hsupp := addRun_support G θ t _ h P.hs hA
  rw [← hys] at hsupp hA
  simp only [List.length_append] at hsupp
  have hm : t + 1 - h.length = (t + 1 - h.length - ys.length) + ys.length := by omega
  rw [hm, addRun_factor G θ t _ ys h _ (List.prefix_refl _)] at hA
  have hstep : stepProb G θ t h ys ≠ 0 := fun h0 => hA (by rw [h0, zero_mul])
  have hrest : G.addRun θ t (t + 1 - h.length - ys.length) (h ++ ys) (h ++ ys) ≠ 0 :=
    fun h0 => hA (by rw [h0, mul_zero])
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne, expDevs_nil_of_stepProb G θ t ys h hstep]
  have hstop : stopDevs G t (h ++ ys) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, hz⟩
    have : t + 1 - h.length - ys.length = (t - h.length - ys.length) + 1 := by
      simp at hl; omega
    rw [this, addRun_self] at hrest
    exact hrest hz
  have hdisc : discDevs G t (h ++ ys) P.D = [] := by
    unfold discDevs; rw [if_neg]; rw [hys]; exact hDd
  rw [hstop, hdisc]
  simp
theorem devs_of_support_disc (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ)
    (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hP : P.hs = hs)
    (hPL : playLaw E p (forced G (prefDevs G t hs ++ stopDevs G t hs)) P ≠ 0) :
    devs G P = prefDevs G t hs ++ stopDevs G t hs := by
  have hpre := prefDevs_pos G t hs
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])] at hPL
  have hN : nodeLaw (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs P ≠ 0 :=
    fun h0 => hPL (by rw [h0, mul_zero])
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs =
      G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  have hDd : G.disclose t hs P.D ≠ 0 := by
    rcases Nat.lt_or_ge hs.length (t + 1) with hlt | hge
    · rw [nodeLaw_stop _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact fun h0 => hN (by rw [h0, mul_zero])
    · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact hN
  unfold devs
  rw [ht, hP]
  have : discDevs G t hs P.D = [] := by unfold discDevs; rw [if_neg hDd]
  rw [this, List.append_nil]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
structure GenRank (Θ : Type*) (K : Type*) [LinearOrder K] where
  κ' : ℕ → Sig Θ → K
  inj : ∀ t t' s s', κ' t s = κ' t' s' → s = s'
  mono : ∀ t s l, l ≠ [] → κ' t s < κ' t (s ++ l)
  share : ∀ t t' s, (∀ e ∈ s, e.1 = 0) → κ' t s = κ' t' s
def WellFormed (G : SenderStrategy Θ) : Prop :=
  ∀ t hs D, G.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
noncomputable def genLex (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) : LexData Θ K p where
  κ P := R.κ' P.t (devs G P)
  w P := playLaw E p (forced G (devs G P)) P
  pos P hP := playLaw_forced_ne_zero E p G P hP
  fin k := by
    by_cases hk : ∃ P0, P0 ∈ feasibleSet p ∧ R.κ' P0.t (devs G P0) = k
    · obtain ⟨P0, -, hP0⟩ := hk
      refine ne_top_of_le_ne_top (b := ∑' P, playLaw E p (forced G (devs G P0)) P) ?_ ?_
      · rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
      · refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}
        · rw [Set.indicator_of_mem hP]
          have := R.inj _ _ _ _ (hP.2.trans hP0.symm)
          rw [this]
        · rw [Set.indicator_of_notMem hP]; exact bot_le
    · have : ∀ P, ({P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}).indicator
          (fun P => playLaw E p (forced G (devs G P)) P) P = 0 := by
        intro P
        exact Set.indicator_of_notMem (s := {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k})
          (fun hP => hk ⟨P, hP⟩) _
      simp only [this, tsum_zero]; exact ENNReal.zero_ne_top
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_S_cls (X : Set (Play Θ)) (t : ℕ) (s : Sig Θ) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) =
      ∑' P, (X ∩ (genLex E p G R).cls (R.κ' t s)).indicator
        (fun P => playLaw E p (forced G s) P) P := by
  unfold LexData.S
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ X ∩ (genLex E p G R).cls (R.κ' t s)
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    have := R.inj _ _ _ _ hP.2.2
    simp only [genLex, this]
  · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]
theorem pathProb_eq_zero_of (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∃ x ∈ h, x.1 θ x.2 = 0) → pathProb G θ t h = 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ ⟨x, hx, hx0⟩
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      simp [pathProb, stepProb, hx0]
    · rw [pathProb_append _ θ t h hh y]
      rcases List.mem_append.1 hx with hx | hx
      · rw [ih hh ⟨x, hx, hx0⟩]; simp
      · simp only [List.mem_singleton] at hx; subst hx; rw [hx0, mul_zero]
theorem nodeLaw_mem' (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) {P : Play Θ}
    (hP : nodeLaw G θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support G θ t h hP
  obtain ⟨hpre, hl, hpos'⟩ := addRun_support G θ t _ h P.hs hadd
  refine ⟨⟨by rw [ht]; exact hpt, fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre)),
    by rw [ht]; omega, fun x hx => hθ ▸ hpos' hpos x hx, hwf _ _ _ hdisc⟩, hθ, ht, hpre⟩
theorem sum_node_nodeLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) :
    ∑' P, (nodeSet p θ t h).indicator (nodeLaw G θ t h) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact nodeLaw_mem' p G hwf hne hlen hpt hpos ((PMF.mem_support_iff _ _).1 hP)
theorem genLex_S_sub_node {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ nodeSet p θ t h) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      ∑' P, X.indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P := by
  rw [genLex_S_cls]
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · rw [Set.indicator_of_mem hPX]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from fun h' => hPc h'.2)]
      by_contra hc
      obtain ⟨hF, hθ, ht, hpre⟩ := hX hPX
      have hd := devs_of_support E p G θ t h hne hlen P hθ ht hpre (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
      from fun h' => hPX h'.1), Set.indicator_of_notMem hPX]
theorem sum_node_playLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    ∑' P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  have hpt : ∀ P ∈ nodeSet p θ t h, playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * nodeLaw G θ t h P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2, nodeLaw_forced_prefix]
  have : ∀ P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (nodeSet p θ t h).indicator (nodeLaw G θ t h) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf hne hlen hpt0 hpos, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t h hne hpos]
    simp
theorem genLex_S_node (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    (genLex E p G R).S (nodeSet p θ t h ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  rw [genLex_S_sub_node E p G R hne hlen _ subset_rfl, sum_node_playLaw E p G hwf hne hlen]
theorem genLex_S_child (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t) (x : Experiment Θ × ℕ) :
    (genLex E p G R).S (nodeSet p θ t (h ++ [x]) ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) := by
  have hsub : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
  rw [genLex_S_sub_node E p G R hne (by omega) _ hsub]
  have hpt : ∀ P ∈ nodeSet p θ t (h ++ [x]), playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) * nodeLaw G θ t (h ++ [x]) P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1
      ((List.prefix_append h [x]).trans hP.2.2.2), nodeLaw_forced_prefix,
      nodeLaw_child G θ t h hlen x P hP.2.1 hP.2.2.1 hP.2.2.2]
    ring
  have : ∀ P, (nodeSet p θ t (h ++ [x])).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) *
        (nodeSet p θ t (h ++ [x])).indicator (nodeLaw G θ t (h ++ [x])) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t (h ++ [x])
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ y ∈ h ++ [x], y.1 θ y.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf (by simp) (by simp; omega) hpt0 hpos, mul_one]
  · push_neg at hpos
    obtain ⟨y, hy, hy0⟩ := hpos
    rcases List.mem_append.1 hy with hy | hy
    · rw [pathProb_eq_zero_of _ θ t h hne ⟨y, hy, hy0⟩]; simp
    · simp only [List.mem_singleton] at hy; subst hy; rw [hy0]; simp
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem ennreal_mul_div_self {a b : ENNReal} (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).2 rfl).symm
theorem forced_nil (G : SenderStrategy Θ) : forced G [] = G := by
  cases G
  simp [forced]
theorem stepProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb]
  | cons y ys ih =>
    intro pre
    simp only [stepProb]
    calc G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact ih _
      _ = 1 := by simp
theorem pathProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≤ 1 := by
  cases h with
  | nil => simp [pathProb]
  | cons x0 r =>
    simp only [pathProb]
    calc G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact stepProb_le_one _ _ _ _ _
      _ = 1 := by simp
theorem pathProb_ne_top (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one G θ t h)
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_nu_eq (B C : Set (Play Θ)) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu B C =
      (genLex E p G R).S (B ∩ C ∩ (genLex E p G R).cls (R.κ' t s)) /
        (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) := by
  have hex : ∃ P, P ∈ B ∩ (genLex E p G R).cls (R.κ' t s) := by
    by_contra hc
    push_neg at hc
    apply hS
    unfold LexData.S
    exact ENNReal.tsum_eq_zero.2 fun P => Set.indicator_of_notMem (hc P) _
  obtain ⟨P, hPB, hPc⟩ := hex
  have hB : (B ∩ feasibleSet p).Nonempty := ⟨P, hPB, hPc.1⟩
  have hkey : (genLex E p G R).key B hB = R.κ' t s := by
    apply LexData.key_eq
    · exact ⟨P, ⟨hPB, hPc.1⟩, hPc.2⟩
    · intro Q hQ
      obtain ⟨l, hl, hk⟩ := hmin Q hQ
      show R.κ' t s ≤ R.κ' Q.t (devs G Q)
      rw [hl, ← hk]
      rcases eq_or_ne l [] with h0 | h0
      · rw [h0, List.append_nil]
      · exact (R.mono _ _ _ h0).le
  rw [LexData.nu_eq _ B C hB, hkey]
theorem node_hmin {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    ∀ P ∈ nodeSet p θ t h ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
  intro P hP
  obtain ⟨⟨hF, hθ, ht, ys, hys⟩, -⟩ := hP
  refine ⟨expDevs G t h ys ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D, ?_, by rw [ht]⟩
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne]
  simp only [List.append_assoc]
theorem node_W_ne_zero {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hN : (nodeSet p θ t h).Nonempty) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  refine mul_ne_zero (mul_ne_zero (E.prior_pos θ) (hQt ▸ hQF.1)) ?_
  have := pathProb_forced_ne_zero G θ t h hne
    (fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)) [] (by simp)
  rwa [List.append_nil] at this
theorem node_W_ne_top {θ : Θ} {t : ℕ} {h : Hist Θ} :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (pathProb_ne_top _ _ _ _)
theorem genLex_exp (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      G.next t h (some σ) * σ θ s := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hsub : nodeSet p θ t h ∩ nodeSet p θ t (h ++ [(σ, s)]) = nodeSet p θ t (h ++ [(σ, s)]) :=
    Set.inter_eq_right.2
      (fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h _).trans hQ.2.2.2⟩)
  rw [hsub, genLex_S_child E p G R hwf hne hlen, hS]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)
theorem tsum_discSet {θ : Θ} {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0) (f : Finset ℕ → ENNReal)
    (hf : ∀ D, f D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∑' P, (discSet p θ t hs).indicator (fun P => f P.D) P = ∑' D, f D := by
  let g : Finset ℕ → Play Θ := fun D => ⟨θ, t, hs, D⟩
  have hg : Function.Injective g := fun D D' h => by simp only [g, Play.mk.injEq] at h; exact h.2.2.2
  rw [← hg.tsum_eq]
  · refine tsum_congr fun D => ?_
    by_cases hD : D ⊆ Finset.Icc 1 (hs.length - 1)
    · rw [Set.indicator_of_mem (show g D ∈ discSet p θ t hs from
        ⟨⟨hpt, hne, hlen, hpos, hD⟩, rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show g D ∉ discSet p θ t hs from fun h' => hD h'.1.2.2.2.2)]
      by_contra hc
      exact hD (hf D (Ne.symm hc))
  · intro P hP
    have hPm : P ∈ discSet p θ t hs := by
      by_contra hc; exact hP (Set.indicator_of_notMem hc _)
    obtain ⟨-, hθ, ht, hhs⟩ := hPm
    refine ⟨P.D, ?_⟩
    obtain ⟨θ', t', hs', D'⟩ := P
    simp only at hθ ht hhs
    simp [g, hθ, ht, hhs]
theorem genLex_stop (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (discSet p θ t h) = G.next t h none := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hdsub : discSet p θ t h ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, by rw [hQ.2.2.2]⟩
  rw [Set.inter_eq_right.2 hdsub, genLex_S_sub_node E p G R hne (by omega) _ hdsub, hS]
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  have heq : ∀ P, (discSet p θ t h).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * G.next t h none *
        (discSet p θ t h).indicator (fun P => G.disclose t h P.D) P := by
    intro P
    by_cases hP : P ∈ discSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP,
        playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1 (by rw [hP.2.2.2]),
        nodeLaw_forced_prefix, nodeLaw_stop G θ t h hlen P hP.2.1 hP.2.2.1 hP.2.2.2]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [heq]
  rw [ENNReal.tsum_mul_left, tsum_discSet p hpt hne (by omega) hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem prefDevs_single (t : ℕ) (x0 : Experiment Θ × ℕ) :
    prefDevs G t [x0] = if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else [] := by
  simp [prefDevs, expDevs]
theorem pathProb_single (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) :
    pathProb G θ t [x0] = G.init x0.1 * x0.1 θ x0.2 := by
  simp [pathProb, stepProb]
theorem playLaw_support (hwf : WellFormed G) (P : Play Θ) (hP : playLaw E p G P ≠ 0) :
    P ∈ feasibleSet p ∧ devs G P = [] := by
  have hP' := hP
  rw [playLaw_apply] at hP'
  have hpt : p P.t ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  have hfh : G.fullHistLaw P.θ P.t P.hs ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  cases hhs : P.hs with
  | nil => rw [hhs, fullHistLaw_nil] at hfh; exact absurd rfl hfh
  | cons x0 r =>
    rw [hhs, fullHistLaw_cons] at hfh
    have hinit : G.init x0.1 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hnat : x0.1 P.θ x0.2 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hpre : [x0] <+: P.hs := by rw [hhs]; exact List.prefix_cons_inj x0 |>.2 (List.nil_prefix)
    have hlen : [x0].length ≤ P.t + 1 := by simp
    have hpd : prefDevs G P.t [x0] = [] := by rw [prefDevs_single]; simp [hinit]
    have hPL : playLaw E p (forced G (prefDevs G P.t [x0])) P ≠ 0 := by rw [hpd, forced_nil]; exact hP
    have hdev := devs_of_support E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre hPL
    rw [playLaw_node E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre] at hP
    have hN : nodeLaw G P.θ P.t [x0] P ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
    have hmem := nodeLaw_mem' p G hwf (by simp) hlen hpt
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnat) hN
    exact ⟨hmem.1, hdev.trans hpd⟩
theorem sum_feasible_playLaw (hwf : WellFormed G) :
    ∑' P, (feasibleSet p).indicator (playLaw E p G) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact (playLaw_support E p G hwf P ((PMF.mem_support_iff _ _).1 hP)).1
theorem sum_theta_t_playLaw (θ : Θ) (t : ℕ) :
    ∑' P, {P : Play Θ | P.θ = θ ∧ P.t = t}.indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← PMF.toOuterMeasure_apply]
  unfold playLaw
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single θ]
  · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single t]
    · congr 1
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 ?_, mul_one]
      intro P hP
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ⟨rfl, rfl⟩
    · intro t' ht'
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
      rw [Set.disjoint_left]
      intro P hP hPS
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ht' hPS.2
  · intro θ' hθ'
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
    rw [Set.disjoint_left]
    intro P hP hPS
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
    obtain ⟨t', -, hs, -, D, -, rfl⟩ := hP
    exact hθ' hPS.1
theorem sum_root_node (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    ∑' P, (nodeSet p θ t []).indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← sum_theta_t_playLaw E p G θ t]
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ nodeSet p θ t []
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
      from ⟨hP.2.1, hP.2.2.1⟩)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hS : P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
    · rw [Set.indicator_of_mem hS]
      by_contra hc
      exact hP ⟨(playLaw_support E p G hwf P (Ne.symm hc)).1, hS.1, hS.2, List.nil_prefix⟩
    · rw [Set.indicator_of_notMem hS]
theorem genLex_S_root (hwf : WellFormed G) (t : ℕ) (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) :
    (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t [])) =
      ∑' P, B.indicator (playLaw E p G) P := by
  rw [genLex_S_cls, forced_nil]
  refine tsum_congr fun P => ?_
  by_cases hPB : P ∈ B
  · rw [Set.indicator_of_mem hPB]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t [])
    · rw [Set.indicator_of_mem (show P ∈ B ∩ (genLex E p G R).cls (R.κ' t []) from ⟨hPB, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
        fun h' => hPc h'.2)]
      by_contra hc
      have hs := (playLaw_support E p G hwf P (Ne.symm hc)).2
      exact hPc ⟨hB hPB, by
        show R.κ' P.t (devs G P) = _
        rw [hs]; exact R.share _ _ _ (by simp)⟩
  · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
      fun h' => hPB h'.1), Set.indicator_of_notMem hPB]
theorem root_hmin (B : Set (Play Θ)) (t : ℕ) :
    ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = [] ++ l ∧ R.κ' P.t [] = R.κ' t [] :=
  fun P _ => ⟨devs G P, rfl, R.share _ _ _ (by simp)⟩
theorem genLex_root (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    (genLex E p G R).nu (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t := by
  have hS1 := genLex_S_root E p G R hwf t (feasibleSet p) subset_rfl
  rw [sum_feasible_playLaw E p G hwf] at hS1
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact one_ne_zero), hS1,
    div_one, show feasibleSet p ∩ nodeSet p θ t [] = nodeSet p θ t [] from
      Set.inter_eq_right.2 (fun P hP => hP.1),
    genLex_S_root E p G R hwf t _ (fun P hP => hP.1), sum_root_node E p G hwf]
theorem genLex_init (hwf : WellFormed G) (θ : Θ) (t : ℕ) (σ₀ : Experiment Θ) (s₀ : ℕ)
    (hN : (nodeSet p θ t []).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = G.init σ₀ * σ₀ θ s₀ := by
  obtain ⟨Q, hQF, hQθ, hQt, -⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hS1 := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at hS1
  have hW : E.prior θ * p t ≠ 0 := mul_ne_zero (E.prior_pos θ) hpt
  have hWt : E.prior θ * p t ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact hW), hS1]
  have hsub : nodeSet p θ t [] ∩ nodeSet p θ t [(σ₀, s₀)] = nodeSet p θ t [(σ₀, s₀)] :=
    Set.inter_eq_right.2 (fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩)
  rw [hsub]
  by_cases hinit : G.init σ₀ = 0
  · have h0 : nodeSet p θ t [(σ₀, s₀)] ∩ (genLex E p G R).cls (R.κ' t []) = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP hPc
      have hd := R.inj _ _ _ _ hPc.2
      obtain ⟨-, -, ht, ys, hys⟩ := hP
      unfold devs at hd
      rw [← hys, List.singleton_append, ← List.singleton_append,
        prefDevs_append G _ [(σ₀, s₀)] ys (by simp), prefDevs_single] at hd
      simp [hinit] at hd
    rw [LexData.S_empty_of _ h0, hinit, zero_mul, ENNReal.zero_div]
  · have hpd : prefDevs G t [(σ₀, s₀)] = [] := by rw [prefDevs_single]; simp [hinit]
    have hS2 := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
    rw [hpd, forced_nil, pathProb_single] at hS2
    rw [hS2]
    exact ennreal_mul_div_self hW hWt
theorem playLaw_at_disc (s : Sig Θ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = hs) :
    playLaw E p (forced G s) P = E.prior θ * p t * pathProb (forced G s) θ t hs *
      (if hs.length ≤ t then (forced G s).next t hs none else 1) *
      (forced G s).disclose t hs P.D := by
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])]
  split_ifs with hl
  · rw [nodeLaw_stop _ θ t hs hl P hθ ht hP]; ring
  · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP]; ring
theorem stopF_ne_zero (t : ℕ) (hs : Hist Θ) (l : Sig Θ) (hl : ∀ e ∈ l, ∀ σ, e ≠ (hs.length, SAct.exp σ))
    (hl' : ∀ e ∈ l, e ≠ (hs.length, SAct.stop)) :
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs ++ l)).next t hs none
      else 1) ≠ 0 := by
  split_ifs with hlen
  · have hpre := prefDevs_pos G t hs
    have hnoexp : ∀ σ, (hs.length, SAct.exp σ) ∉ prefDevs G t hs ++ stopDevs G t hs ++ l := by
      intro σ hσ
      simp only [List.mem_append] at hσ
      rcases hσ with (h1 | h1) | h1
      · have := hpre _ h1; simp at this
      · simp [stopDevs] at h1
      · exact hl _ h1 σ rfl
    by_cases hn : G.next t hs none = 0
    · rw [forced_next_stop G _ t hs ?_ hnoexp]
      · simp
      · simp [stopDevs, hn, hlen]
    · rw [forced_next_nostop G _ t hs ?_ hnoexp]
      · exact hn
      · intro h1
        simp only [List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs, hn] at h1
        · exact hl' _ h1 rfl
  · exact one_ne_zero
theorem disc_hmin (θ : Θ) (t : ℕ) (hs : Hist Θ) :
    ∀ P ∈ discSet p θ t hs ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t hs ++ stopDevs G t hs) ++ l ∧
        R.κ' P.t (prefDevs G t hs ++ stopDevs G t hs) =
          R.κ' t (prefDevs G t hs ++ stopDevs G t hs) := by
  intro P hP
  obtain ⟨⟨-, -, ht, hhs⟩, -⟩ := hP
  exact ⟨discDevs G t hs P.D, by unfold devs; rw [ht, hhs], by rw [ht]⟩
theorem genLex_S_disc (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ discSet p θ t hs) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      ∑' P, X.indicator (fun P => E.prior θ * p t *
        pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
        (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none
          else 1) * G.disclose t hs P.D) P := by
  rw [genLex_S_cls]
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs = G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    have hpre := prefDevs_pos G t hs
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · obtain ⟨hF, hθ, ht, hP⟩ := hX hPX
    rw [Set.indicator_of_mem hPX]
    rw [← hfd, ← playLaw_at_disc E p G _ θ t hs hne hlen P hθ ht hP]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ _ from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPc h'.2)]
      by_contra hc
      have hd := devs_of_support_disc E p G θ t hs hne hlen P hθ ht hP (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPX h'.1),
      Set.indicator_of_notMem hPX]
theorem genLex_disc (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hN : (discSet p θ t hs).Nonempty) :
    (genLex E p G R).nu (discSet p θ t hs) (leafSet p θ t hs D) = G.disclose t hs D := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hlen : hs.length ≤ t + 1 := hQhs ▸ hQt ▸ hQF.2.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set W := E.prior θ * p t * pathProb (forced G s1) θ t hs *
    (if hs.length ≤ t then (forced G s1).next t hs none else 1) with hWdef
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
    · have := pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
        intro e he; simp [stopDevs] at he; rw [he.2])
      exact this
    · have := stopF_ne_zero G t hs [] (by simp) (by simp)
      simpa using this
  have hWt : W ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (pathProb_ne_top _ _ _ _)) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.one_ne_top
  have hS1 := genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl
  have hsum : ∀ X : Set (Play Θ), X ⊆ discSet p θ t hs →
      ∑' P, X.indicator (fun P => W * G.disclose t hs P.D) P =
        W * ∑' P, X.indicator (fun P => G.disclose t hs P.D) P := by
    intro X _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  rw [hsum _ subset_rfl, tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one] at hS1
  rw [genLex_nu_eq E p G R _ _ t s1 (disc_hmin p G R θ t hs) (by rw [hS1]; exact hW0), hS1]
  have hleaf : discSet p θ t hs ∩ leafSet p θ t hs D ⊆ discSet p θ t hs := Set.inter_subset_left
  rw [genLex_S_disc E p G R θ t hs hne hlen _ hleaf, hsum _ hleaf]
  have : ∑' P, (discSet p θ t hs ∩ leafSet p θ t hs D).indicator
      (fun P => G.disclose t hs P.D) P =
      ∑' P, (discSet p θ t hs).indicator
        (fun P => if P.D = D then G.disclose t hs P.D else 0) P := by
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP]
      by_cases hD : P.D = D
      · rw [if_pos hD, Set.indicator_of_mem (show P ∈ discSet p θ t hs ∩ leafSet p θ t hs D from
          ⟨hP, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hD⟩)]
      · rw [if_neg hD, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ leafSet p θ t hs D
          from fun h' => hD h'.2.2.2.2.2)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ _
        from fun h' => hP h'.1)]
  rw [this, tsum_discSet p hpt hne hlen hpos (fun D' => if D' = D then G.disclose t hs D' else 0) (by
    intro D' hD'
    split_ifs at hD' with h1
    · exact hwf _ _ _ hD'
    · exact absurd rfl hD')]
  rw [tsum_ite_eq]
  exact ennreal_mul_div_self hW0 hWt
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem oddsCond_of {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy a b a' b' : ENNReal} (h1 : ν (X ∪ Y) X = a / (a + b)) (h2 : ν (X ∪ Y) Y = b / (a + b))
    (h3 : ν (X' ∪ Y') X' = a' / (a' + b')) (h4 : ν (X' ∪ Y') Y' = b' / (a' + b'))
    (hc : a' * qy * b = b' * qx * a) : OddsCond ν X Y X' Y' qx qy := by
  unfold OddsCond
  rw [h1, h2, h3, h4]
  simp only [div_eq_mul_inv]
  calc a' * (a' + b')⁻¹ * qy * (b * (a + b)⁻¹)
      = (a' * qy * b) * ((a' + b')⁻¹ * (a + b)⁻¹) := by ring
    _ = (b' * qx * a) * ((a' + b')⁻¹ * (a + b)⁻¹) := by rw [hc]
    _ = b' * (a' + b')⁻¹ * qx * (a * (a + b)⁻¹) := by ring
theorem oddsCond_self (ν : ConditionalLaw (Play Θ)) (X X' : Set (Play Θ)) (q : ENNReal) :
    OddsCond ν X X X' X' q q := rfl
theorem pathProb_cross (G G' : SenderStrategy Θ) (θ θ' : Θ) (t : ℕ) :
    ∀ h : Hist Θ, pathProb G θ t h * pathProb G' θ' t h =
      pathProb G θ' t h * pathProb G' θ t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp [pathProb]
  | append_singleton h y ih =>
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb_single]
      ring
    · rw [pathProb_append _ θ t h hh, pathProb_append _ θ' t h hh, pathProb_append _ θ' t h hh,
        pathProb_append _ θ t h hh]
      calc pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 *
            (pathProb G' θ' t h * G'.next t h (some y.1) * y.1 θ' y.2)
          = (pathProb G θ t h * pathProb G' θ' t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by ring
        _ = (pathProb G θ' t h * pathProb G' θ t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by
            rw [ih]
        _ = _ := by ring
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
theorem genLex_S_union (X Y C : Set (Play Θ)) (hXY : Disjoint X Y) :
    (genLex E p G R).S ((X ∪ Y) ∩ C) = (genLex E p G R).S (X ∩ C) + (genLex E p G R).S (Y ∩ C) := by
  unfold LexData.S
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun P => ?_
  rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
  exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hXY
theorem nu_of_empty (B C : Set (Play Θ)) (hB : ¬ (B ∩ feasibleSet p).Nonempty) :
    (genLex E p G R).nu B C = 0 := by
  unfold LexData.nu; rw [dif_neg hB]
theorem genLex_pair (X Y : Set (Play Θ)) (hXY : Disjoint X Y) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
      (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu (X ∪ Y) X = (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) ∧
    (genLex E p G R).nu (X ∪ Y) Y = (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) := by
  have hU := genLex_S_union E p G R X Y ((genLex E p G R).cls (R.κ' t s)) hXY
  rw [← hU] at hS
  rw [genLex_nu_eq E p G R _ _ t s hmin hS, genLex_nu_eq E p G R _ _ t s hmin hS, hU,
    Set.inter_eq_right.2 Set.subset_union_left, Set.inter_eq_right.2 Set.subset_union_right]
  exact ⟨rfl, rfl⟩
theorem genLex_odds (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) (hXY : Disjoint X Y)
    (hXY' : Disjoint X' Y') (t t' : ℕ) (s s' : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hmin' : ∀ P ∈ (X' ∪ Y') ∩ feasibleSet p, ∃ l, devs G P = s' ++ l ∧ R.κ' P.t s' = R.κ' t' s')
    (a b a' b' : ENNReal)
    (ha : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) = a)
    (hb : (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) = b)
    (ha' : (genLex E p G R).S (X' ∩ (genLex E p G R).cls (R.κ' t' s')) = a')
    (hb' : (genLex E p G R).S (Y' ∩ (genLex E p G R).cls (R.κ' t' s')) = b')
    (hne : ((X ∪ Y) ∩ feasibleSet p).Nonempty → a + b ≠ 0)
    (hne' : ((X' ∪ Y') ∩ feasibleSet p).Nonempty → a' + b' ≠ 0)
    (hc : a' * qy * b = b' * qx * a) : OddsCond (genLex E p G R).nu X Y X' Y' qx qy := by
  by_cases h1 : ((X ∪ Y) ∩ feasibleSet p).Nonempty
  · by_cases h2 : ((X' ∪ Y') ∩ feasibleSet p).Nonempty
    · obtain ⟨e1, e2⟩ := genLex_pair E p G R X Y hXY t s hmin (by rw [ha, hb]; exact hne h1)
      have hS' := hne' h2
      rw [← ha', ← hb'] at hS'
      obtain ⟨e3, e4⟩ := genLex_pair E p G R X' Y' hXY' t' s' hmin' hS'
      rw [ha, hb] at e1 e2
      rw [ha', hb'] at e3 e4
      exact oddsCond_of e1 e2 e3 e4 hc
    · unfold OddsCond
      rw [nu_of_empty E p G R _ _ h2, nu_of_empty E p G R _ _ h2]
      simp
  · unfold OddsCond
    rw [nu_of_empty E p G R _ _ h1, nu_of_empty E p G R _ _ h1]
    simp
theorem node_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (h h' : Hist Θ) :
    Disjoint (nodeSet p θ t h) (nodeSet p θ' t h') :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)
theorem nodeW_of_mem {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) {P : Play Θ}
    (hP : P ∈ nodeSet p θ t h) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 :=
  node_W_ne_zero E p G hne ⟨P, hP⟩
theorem genLex_odds_exp (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ)
    (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h)
      (nodeSet p θ t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s) := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hne' : h ++ [(σ, s)] ≠ [] := by simp
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (nodeSet p θ t (h ++ [(σ, s)]) ∪ nodeSet p θ' t (h ++ [(σ, s)])) ∩
      feasibleSet p, ∃ l, devs G P = prefDevs G t (h ++ [(σ, s)]) ++ l ∧
        R.κ' P.t (prefDevs G t (h ++ [(σ, s)])) = R.κ' t (prefDevs G t (h ++ [(σ, s)])) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (node_disjoint p hθ t _ _) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).2
  · rw [pathProb_append _ θ t h hne, pathProb_append _ θ' t h hne]
    dsimp only
    have hc := pathProb_cross (forced G (prefDevs G t (h ++ [(σ, s)])))
      (forced G (prefDevs G t h)) θ θ' t h
    set n := (forced G (prefDevs G t (h ++ [(σ, s)]))).next t h (some σ)
    calc E.prior θ * p t * (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h * n * σ θ s) *
          σ θ' s * (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
universe u
variable {Θ : Type u} {A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)
noncomputable def discW (θ : Θ) (t : ℕ) (hs : Hist Θ) : ENNReal :=
  E.prior θ * p t * pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none else 1)
theorem genLex_S_disc_full (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) :
    (genLex E p G R).S (discSet p θ t hs ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      discW E p G θ t hs := by
  rw [genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl]
  have hsum : ∑' P, (discSet p θ t hs).indicator (fun P => discW E p G θ t hs *
      G.disclose t hs P.D) P = discW E p G θ t hs *
        ∑' P, (discSet p θ t hs).indicator (fun P => G.disclose t hs P.D) P := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  unfold discW at hsum ⊢
  rw [hsum]
  by_cases hpt : p t = 0
  · simp [hpt]
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · rw [tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD), PMF.tsum_coe, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t hs hne hpos]
    simp
theorem discW_ne_zero (θ : Θ) (t : ℕ) (hs : Hist Θ) (hN : (discSet p θ t hs).Nonempty) :
    discW E p G θ t hs ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
  · exact pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
      intro e he; simp [stopDevs] at he; rw [he.2])
  · have := stopF_ne_zero G t hs [] (by simp) (by simp)
    simpa using this
theorem disc_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (hs : Hist Θ) :
    Disjoint (discSet p θ t hs) (discSet p θ' t hs) :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)
theorem genLex_odds_stop (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h)
      (discSet p θ' t h) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (discSet p θ t h ∪ discSet p θ' t h) ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t h ++ stopDevs G t h) ++ l ∧
        R.κ' P.t (prefDevs G t h ++ stopDevs G t h) = R.κ' t (prefDevs G t h ++ stopDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t h P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t h P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (disc_disjoint p hθ t h) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_disc_full E p G R hwf θ t h hne (by omega))
    (genLex_S_disc_full E p G R hwf θ' t h hne (by omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t h ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t h ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · unfold discW
    have hc := pathProb_cross (forced G (prefDevs G t h ++ stopDevs G t h))
      (forced G (prefDevs G t h)) θ θ' t h
    set F := (if h.length ≤ t then (forced G (prefDevs G t h ++ stopDevs G t h)).next t h none
      else 1)
    calc E.prior θ * p t * pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h * F * 1 *
          (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring
theorem genLex_odds_disc (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    OddsCond (genLex E p G R).nu (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  by_cases hok : hs ≠ [] ∧ hs.length ≤ t + 1
  swap
  · have h0 : ¬ ((discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p).Nonempty := by
      rintro ⟨P, hP | hP, hF⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
    unfold OddsCond
    rw [nu_of_empty E p G R _ _ h0, nu_of_empty E p G R _ _ h0]
    simp
  obtain ⟨hne, hlen⟩ := hok
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set s2 := s1 ++ discDevs G t hs D
  have hmin : ∀ P ∈ (discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p, ∃ l,
      devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t hs P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t hs P ⟨hP, hF⟩
  have hdevs : ∀ θ'' P, P ∈ leafSet p θ'' t hs D → devs G P = s2 := by
    intro θ'' P hP
    obtain ⟨-, -, ht, hhs, hD⟩ := hP
    unfold devs; rw [ht, hhs, hD]
  have hmin' : ∀ P ∈ (leafSet p θ t hs D ∪ leafSet p θ' t hs D) ∩ feasibleSet p, ∃ l,
      devs G P = s2 ++ l ∧ R.κ' P.t s2 = R.κ' t s2 := by
    rintro P ⟨hP | hP, hF⟩
    · exact ⟨[], by rw [hdevs θ P hP, List.append_nil], by rw [hP.2.2.1]⟩
    · exact ⟨[], by rw [hdevs θ' P hP, List.append_nil], by rw [hP.2.2.1]⟩
  have hleafS : ∀ θ'', (genLex E p G R).S (leafSet p θ'' t hs D ∩
      (genLex E p G R).cls (R.κ' t s2)) =
      ∑' P, (leafSet p θ'' t hs D).indicator (fun P => playLaw E p (forced G s2) P) P := by
    intro θ''
    rw [genLex_S_cls]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ leafSet p θ'' t hs D
    · have hc : P ∈ (genLex E p G R).cls (R.κ' t s2) :=
        ⟨hP.1, by show R.κ' P.t (devs G P) = _; rw [hdevs θ'' P hP, hP.2.2.1]⟩
      rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from ⟨hP, hc⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from fun h' => hP h'.1)]
  have hleafV : ∀ θ'' P, P ∈ leafSet p θ'' t hs D →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q =
        playLaw E p (forced G s2) P := by
    intro θ'' P hP
    have hsing : leafSet p θ'' t hs D = {P} := by
      have := leafSet_eq_singleton hP.1
      rw [hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2] at this
      exact this
    rw [hsing, tsum_eq_single P]
    · rw [Set.indicator_of_mem (Set.mem_singleton P)]
    · intro Q hQ
      rw [Set.indicator_of_notMem (by simpa using hQ)]
  have hleaf0 : ∀ θ'', (leafSet p θ'' t hs D) = ∅ →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q = 0 := by
    intro θ'' h0; rw [h0]; simp
  refine genLex_odds E p G R _ _ _ _ _ _ (disc_disjoint p hθ t hs)
    (Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)) t t _ _ hmin hmin'
    _ _ _ _ (genLex_S_disc_full E p G R hwf θ t hs hne hlen)
    (genLex_S_disc_full E p G R hwf θ' t hs hne hlen) (hleafS θ) (hleafS θ') ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t hs ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t hs ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, hF⟩
    · intro h0
      have := (add_eq_zero.1 h0).1
      rw [hleafV θ P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ P hP]; exact this)
    · intro h0
      have := (add_eq_zero.1 h0).2
      rw [hleafV θ' P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ' P hP]; exact this)
  ·
    have hzero : ∀ θ₁ θ₂, (∃ P, P ∈ leafSet p θ₁ t hs D) → leafSet p θ₂ t hs D = ∅ →
        discW E p G θ₂ t hs = 0 := by
      intro θ₁ θ₂ ⟨P, hP⟩ h0
      unfold discW
      have : ∃ x ∈ hs, x.1 θ₂ x.2 = 0 := by
        by_contra hc
        push_neg at hc
        have hm : (⟨θ₂, t, hs, D⟩ : Play Θ) ∈ leafSet p θ₂ t hs D := by
          obtain ⟨hF, -, ht, hhs, hD⟩ := hP
          refine ⟨⟨ht ▸ hF.1, hne, by omega, hc, hhs ▸ hD ▸ hF.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
        rw [h0] at hm; exact hm
      rw [pathProb_eq_zero_of _ θ₂ t hs hne this]
      simp
    by_cases h1 : ∃ P, P ∈ leafSet p θ t hs D
    · by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · obtain ⟨P, hP⟩ := h1
        obtain ⟨P', hP'⟩ := h2
        rw [hleafV θ P hP, hleafV θ' P' hP',
          playLaw_at_disc E p G s2 θ t hs hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2.1,
          playLaw_at_disc E p G s2 θ' t hs hne hlen P' hP'.2.1 hP'.2.2.1 hP'.2.2.2.1,
          hP.2.2.2.2, hP'.2.2.2.2]
        unfold discW
        have hc := pathProb_cross (forced G s2) (forced G s1) θ θ' t hs
        set F2 := (if hs.length ≤ t then (forced G s2).next t hs none else 1)
        set F1 := (if hs.length ≤ t then (forced G s1).next t hs none else 1)
        set d := (forced G s2).disclose t hs D
        calc E.prior θ * p t * pathProb (forced G s2) θ t hs * F2 * d * 1 *
              (E.prior θ' * p t * pathProb (forced G s1) θ' t hs * F1)
            = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ t hs * pathProb (forced G s1) θ' t hs) := by ring
          _ = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ' t hs * pathProb (forced G s1) θ t hs) := by rw [hc]
          _ = _ := by ring
      · push_neg at h2
        have he : leafSet p θ' t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [hleaf0 θ' he, hzero θ θ' h1 he]
        simp
    · push_neg at h1
      have he : leafSet p θ t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h1
      rw [hleaf0 θ he]
      by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · rw [hzero θ' θ h2 he]; simp
      · push_neg at h2
        rw [hleaf0 θ' (Set.eq_empty_iff_forall_notMem.2 h2)]
        simp
theorem genLex_odds_init (hwf : WellFormed G) (θ θ' : Θ) (t t' : ℕ) (σ₀ : Experiment Θ)
    (s₀ : ℕ) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ' t' [])
      (nodeSet p θ t [(σ₀, s₀)]) (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀) := by
  by_cases hθt : θ = θ' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := hθt; exact oddsCond_self _ _ _ _
  have hdis : ∀ h h' : Hist Θ, Disjoint (nodeSet p θ t h) (nodeSet p θ' t' h') :=
    fun h h' => Set.disjoint_left.2 fun P hP hP' =>
      hθt ⟨hP.2.1.symm.trans hP'.2.1, hP.2.2.1.symm.trans hP'.2.2.1⟩
  set s1 := prefDevs G t [(σ₀, s₀)]
  have hs1 : prefDevs G t' [(σ₀, s₀)] = s1 := by simp only [s1, prefDevs_single]
  have hpos0 : ∀ e ∈ s1, e.1 = 0 := by
    intro e he; simp only [s1, prefDevs_single] at he; split_ifs at he <;> simp_all
  have hk1 : R.κ' t' s1 = R.κ' t s1 := R.share _ _ _ hpos0
  have hk0 : R.κ' t' [] = R.κ' t [] := R.share _ _ _ (by simp)
  have hmin' : ∀ P ∈ (nodeSet p θ t [(σ₀, s₀)] ∪ nodeSet p θ' t' [(σ₀, s₀)]) ∩ feasibleSet p,
      ∃ l, devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R (by simp) P ⟨hP, hF⟩
    · obtain ⟨l, hl, hk⟩ := node_hmin p G R (by simp) P ⟨hP, hF⟩
      rw [hs1] at hl hk
      exact ⟨l, hl, hk.trans hk1⟩
  have ha := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at ha
  have hb := genLex_S_root E p G R hwf t' (nodeSet p θ' t' []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf, hk0] at hb
  have ha' := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single] at ha'
  have hb' := genLex_S_node E p G R hwf (θ := θ') (t := t') (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single, hs1, hk1] at hb'
  refine genLex_odds E p G R _ _ _ _ _ _ (hdis _ _) (hdis _ _) t t _ _
    (root_hmin p G R _ t) hmin' _ _ _ _ ha hb ha' hb' ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => mul_ne_zero (E.prior_pos θ) (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).1
    · exact fun h0 => mul_ne_zero (E.prior_pos θ') (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single] at this
      exact this (add_eq_zero.1 h0).1
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single, hs1] at this
      exact this (add_eq_zero.1 h0).2
  · dsimp only
    ring
theorem genLex_isInduced (hwf : WellFormed G) : IsInduced E p G (genLex E p G R).nu where
  root := genLex_root E p G R hwf
  init := genLex_init E p G R hwf
  exp := fun θ t h σ s hne hlen hN => genLex_exp E p G R hwf θ t h σ s hne hlen hN
  stop := fun θ t h hne hlen hN => genLex_stop E p G R hwf θ t h hne hlen hN
  disc := genLex_disc E p G R hwf
  odds_init := genLex_odds_init E p G R hwf
  odds_exp := fun θ θ' t h σ s hne hlen => genLex_odds_exp E p G R hwf θ θ' t h σ s hne hlen
  odds_stop := fun θ θ' t h hne hlen => genLex_odds_stop E p G R hwf θ θ' t h hne hlen
  odds_disc := genLex_odds_disc E p G R hwf
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]
def isDisc : ℕ × SAct Θ → Bool
  | (_, SAct.disc _) => true
  | _ => false
def isStop : ℕ × SAct Θ → Bool
  | (_, SAct.stop) => true
  | _ => false
def nDisc (s : Sig Θ) : ℕ := (s.filter isDisc).length
def nStop (s : Sig Θ) : ℕ := (s.filter isStop).length
open Classical in
noncomputable def exh (t : ℕ) (s : Sig Θ) : ℕ :=
  if 1 ≤ t ∧ ∃ σ, (t, SAct.exp σ) ∈ s then 1 else 0
noncomputable def wcode (s : Sig Θ) : Ordinal.{u} := Ordinal.typein (@WellOrderingRel (Sig Θ)) s
theorem wcode_inj : Function.Injective (wcode (Θ := Θ)) := fun a b h =>
  (Function.Embedding.apply_eq_iff_eq (Ordinal.typein WellOrderingRel).toEmbedding a b).mp h
abbrev RK := Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Ordinal.{u}))))
noncomputable def key (t : ℕ) (s : Sig Θ) : RK :=
  toLex (nDisc s, toLex (exh t s, toLex (nStop s, toLex (s.length, wcode s))))
theorem nDisc_append (s l : Sig Θ) : nDisc (s ++ l) = nDisc s + nDisc l := by
  simp [nDisc, List.filter_append]
theorem nStop_append (s l : Sig Θ) : nStop (s ++ l) = nStop s + nStop l := by
  simp [nStop, List.filter_append]
theorem exh_mono (t : ℕ) (s l : Sig Θ) : exh t s ≤ exh t (s ++ l) := by
  unfold exh
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso
    obtain ⟨ht, σ, hσ⟩ := h1
    exact h2 ⟨ht, σ, List.mem_append_left _ hσ⟩
  · exact Nat.zero_le _
  · exact le_refl _
theorem exh_le_one (t : ℕ) (s : Sig Θ) : exh t s ≤ 1 := by
  unfold exh; split_ifs <;> omega
theorem key_lt_of (t t' : ℕ) (s s' : Sig Θ) (h1 : nDisc s ≤ nDisc s') (h2 : exh t s ≤ exh t' s')
    (h3 : nStop s ≤ nStop s') (h4 : s.length < s'.length) : key t s < key t' s' := by
  unfold key
  rcases h1.lt_or_eq with h1 | h1
  · rw [Prod.Lex.toLex_lt_toLex]; left; exact h1
  · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h1, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · rw [Prod.Lex.toLex_lt_toLex]; left; exact h2
    · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h2, ?_⟩
      rcases h3.lt_or_eq with h3 | h3
      · rw [Prod.Lex.toLex_lt_toLex]; left; exact h3
      · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨h3, ?_⟩
        rw [Prod.Lex.toLex_lt_toLex]; left; exact h4
noncomputable def rank (Θ : Type u) [Fintype Θ] [DecidableEq Θ] : GenRank Θ RK where
  κ' := key
  inj t t' s s' h := by
    have h2 := congrArg (fun x => (ofLex (ofLex (ofLex (ofLex (ofLex x).2).2).2).2)) h
    simp only [key, ofLex_toLex] at h2
    exact wcode_inj h2
  mono t s l hl := key_lt_of t t s (s ++ l) (by rw [nDisc_append]; omega) (exh_mono t s l)
    (by rw [nStop_append]; omega) (by simp only [List.length_append]; have := List.length_pos_iff.2 hl; omega)
  share t t' s hs := by
    have hexh : ∀ t, exh t s = 0 := by
      intro t
      unfold exh
      rw [if_neg]
      rintro ⟨ht, σ, hσ⟩
      have := hs _ hσ
      simp at this; omega
    simp only [key, hexh]
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Bridge
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
theorem uLow_le_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    E.uLow π ≤ c ↔ ∃ a ∈ E.Astar π, E.us a ≤ c := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csInf_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddBelow
    exact ⟨a, ha, by unfold Environment.uLow at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans hc
theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a ∈ E.Astar π, c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := ((Set.toFinite _).image _).isClosed.csSup_mem
      ((astar_ne E π).image E.us) ((Set.toFinite _).image _).bddAbove
    exact ⟨a, ha, by unfold Environment.uBar at h; rw [he]; exact h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)
theorem uLow_le_uBar [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : E.uLow π ≤ E.uBar π := by
  obtain ⟨a, ha⟩ := astar_ne E π
  exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨a, ha, rfl⟩).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨a, ha, rfl⟩)
theorem continuous_recvPayoff (E : Environment Θ A) (a : A) :
    Continuous fun π : Θ → ℝ => E.recvPayoff π a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => (continuous_apply θ).mul continuous_const
theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Θ → ℝ | a ∈ E.Astar π} := by
  have : {π : Θ → ℝ | a ∈ E.Astar π} =
      ⋂ a', {π : Θ → ℝ | E.recvPayoff π a' ≤ E.recvPayoff π a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  exact isClosed_iInter fun a' => isClosed_le (continuous_recvPayoff E a')
    (continuous_recvPayoff E a)
theorem isClosed_uLow_le [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | E.uLow π ≤ c} := by
  have : {π : Θ → ℝ | E.uLow π ≤ c} =
      ⋃ a ∈ (Finset.univ.filter fun a => E.us a ≤ c), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, uLow_le_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a
theorem isClosed_le_uBar [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Θ → ℝ | c ≤ E.uBar π} := by
  have : {π : Θ → ℝ | c ≤ E.uBar π} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a), {π : Θ → ℝ | a ∈ E.Astar π} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a
theorem bridge [Nonempty A] (E : Environment Θ A) (μ₁ μ₂ : Θ → ℝ) (v : ℝ)
    (h₁ : E.uLow μ₁ ≤ v) (h₂ : v ≤ E.uBar μ₂) :
    ∃ μ ∈ segment ℝ μ₁ μ₂, E.uLow μ ≤ v ∧ v ≤ E.uBar μ := by
  set f : ℝ → (Θ → ℝ) := fun l => (1 - l) • μ₁ + l • μ₂ with hf
  have hfc : Continuous f := by
    rw [hf]; fun_prop
  set L := {l : ℝ | E.uLow (f l) ≤ v}
  set U := {l : ℝ | v ≤ E.uBar (f l)}
  have hL : IsClosed L := (isClosed_uLow_le E v).preimage hfc
  have hU : IsClosed U := (isClosed_le_uBar E v).preimage hfc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ L ∪ U := by
    intro l _
    by_cases h : E.uLow (f l) ≤ v
    · exact Or.inl h
    · exact Or.inr ((not_le.1 h).le.trans (uLow_le_uBar E _))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ L :=
    ⟨⟨le_refl _, zero_le_one⟩, by
      show E.uLow (f 0) ≤ v
      simp only [hf, sub_zero, one_smul, zero_smul, add_zero]; exact h₁⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U :=
    ⟨⟨zero_le_one, le_refl _⟩, by
      show v ≤ E.uBar (f 1)
      simp only [hf, sub_self, zero_smul, one_smul, zero_add]; exact h₂⟩
  obtain ⟨l, hl, hlL, hlU⟩ :=
    (isPreconnected_closed_iff.1 isPreconnected_Icc) L U hL hU hcov ⟨0, h0⟩ ⟨1, h1⟩
  refine ⟨f l, ⟨1 - l, l, by linarith [hl.2], hl.1, by ring, rfl⟩, hlL, hlU⟩
end Bridge
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
example : WellFoundedLT (RK.{u}) := inferInstance
noncomputable def St (h : Hist Θ) : Finset Θ := by
  classical exact Finset.univ.filter fun θ => ∀ x ∈ h, x.1 θ x.2 ≠ 0
theorem mem_St {h : Hist Θ} {θ : Θ} : θ ∈ St h ↔ ∀ x ∈ h, x.1 θ x.2 ≠ 0 := by
  classical simp [St]
def Revealed (h : Hist Θ) : Prop := ∃ θ, St h = {θ}
noncomputable def code (θ : Θ) : ℕ := (Fintype.equivFin Θ θ : ℕ) + 3
theorem code_inj : Function.Injective (code (Θ := Θ)) := by
  intro a b h
  unfold code at h
  have : (Fintype.equivFin Θ a : ℕ) = Fintype.equivFin Θ b := by omega
  exact (Fintype.equivFin Θ).injective (Fin.ext this)
theorem three_le_code (θ : Θ) : 3 ≤ code θ := by unfold code; omega
noncomputable def revE : Experiment Θ := fun θ => PMF.pure (code θ)
theorem revE_ne {θ : Θ} {s : ℕ} (h : revE θ s ≠ 0) : s = code θ := by
  simpa [revE, PMF.pure_apply] using h
theorem St_append_revE (h : Hist Θ) (s : ℕ) :
    St (h ++ [(revE, s)]) ⊆ {θ | code θ = s}.toFinset := by
  intro θ hθ
  rw [mem_St] at hθ
  have := hθ (revE, s) (by simp)
  simp only [Set.mem_toFinset, Set.mem_setOf_eq]
  exact (revE_ne this).symm
theorem St_mono {h h' : Hist Θ} (hsub : ∀ x ∈ h, x ∈ h') : St h' ⊆ St h := by
  intro θ hθ
  rw [mem_St] at hθ ⊢
  exact fun x hx => hθ x (hsub x hx)
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ)
def SuppIn (S : Finset Θ) (μ : Θ → ℝ) : Prop := μ ∈ stdSimplex ℝ Θ ∧ ∀ θ, μ θ ≠ 0 → θ ∈ S
def Case1 (v : ℝ) (S : Finset Θ) : Prop := ∀ μ, SuppIn S μ → v < E.uLow μ
def Case2 (v : ℝ) (S : Finset Θ) : Prop := ∀ μ, SuppIn S μ → E.uBar μ < v
noncomputable def vOf (h : Hist Θ) : ℝ := match h with
  | [] => 0
  | x :: _ => v0 x
open Classical in
noncomputable def Rt (h : Hist Θ) : ℝ :=
  if h.length = 1 then vOf v0 h
  else if hne : (St h).Nonempty then
    (if Case1 E (vOf v0 h) (St h) then (St h).inf' hne E.uState else vOf v0 h)
  else vOf v0 h
open Classical in
noncomputable def thStar (h : Hist Θ) : Θ :=
  if hne : (St h).Nonempty then Classical.choose ((St h).exists_min_image E.uState hne)
  else E.prior.support_nonempty.choose
noncomputable def bern (r : ℝ) : PMF ℕ :=
  (PMF.bernoulli (Real.toNNReal (min (max r 0) 1))
    (by rw [Real.toNNReal_le_one]; exact min_le_right _ _)).map fun b => cond b 1 2
theorem bern_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bern r 1 = ENNReal.ofReal r := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.bernoulli_apply, max_eq_left h0, min_eq_left h1, ENNReal.ofReal]
theorem bern_two {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bern r 2 = ENNReal.ofReal (1 - r) := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false, PMF.bernoulli_apply, max_eq_left h0, min_eq_left h1]
  simp only [show (2 : ℕ) ≠ 1 by omega, if_false, if_true, zero_add]
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
  rfl
theorem bern_other {r : ℝ} {s : ℕ} (h1 : s ≠ 1) (h2 : s ≠ 2) : bern r s = 0 := by
  unfold bern
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false]
  rw [if_neg h1, if_neg h2, add_zero]
open Classical in
noncomputable def muB (v : ℝ) (S : Finset Θ) : Θ → ℝ :=
  if hex : ∃ μ, SuppIn S μ ∧ E.uLow μ ≤ v ∧ v ≤ E.uBar μ then Classical.choose hex
  else fun _ => 0
noncomputable def Lmin (h : Hist Θ) : ℝ :=
  if hne : (St h).Nonempty then (St h).inf' hne (naiveLik E h) else 1
open Classical in
noncomputable def zexp (h : Hist Θ) : Experiment Θ :=
  if Case1 E (vOf v0 h) (St h) then fun θ => PMF.pure (if θ = thStar E h then 1 else 2)
  else fun θ => bern (if θ ∈ St h then muB E (vOf v0 h) (St h) θ * Lmin E h / naiveLik E h θ
    else 0)
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR
variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]
def isDisc : ℕ × SAct Θ → Bool
  | (_, SAct.disc _) => true
  | _ => false
def isStop : ℕ × SAct Θ → Bool
  | (_, SAct.stop) => true
  | _ => false
def nDisc (s : Sig Θ) : ℕ := (s.filter isDisc).length
def nStop (s : Sig Θ) : ℕ := (s.filter isStop).length
open Classical in
noncomputable def desTail (rev : Experiment Θ) (s : Sig Θ) : Option ℕ :=
  match s.reverse with
  | (_, SAct.disc _) :: (_, SAct.exp σ o) :: _ => if σ = rev then some o else none
  | _ => none
open Classical in
noncomputable def exh (t : ℕ) (s : Sig Θ) : ℕ :=
  if 1 ≤ t ∧ ∃ σ o, (t, SAct.exp σ o) ∈ s then 1 else 0
def firstExp (t : ℕ) : Sig Θ → Option (Experiment Θ)
  | [] => none
  | (k, SAct.exp σ _) :: r => if k = t then some σ else firstExp t r
  | _ :: r => firstExp t r
open Classical in
noncomputable def fl (rev : Experiment Θ) (t : ℕ) (s : Sig Θ) : ℕ :=
  if exh t s = 1 ∧ firstExp t s ≠ some rev then 1 else 0
open Classical in
noncomputable def c3 (N t : ℕ) (s : Sig Θ) : ℕ :=
  if ∃ e ∈ s, e.1 ≠ 0 then N - t else 0
def desHead (rev : Experiment Θ) (s : Sig Θ) : Prop :=
  ∃ σ0 o0 o, s = [(0, SAct.exp σ0 o0), (1, SAct.exp rev o)]
open Classical in
noncomputable def wcode (rev : Experiment Θ) (s : Sig Θ) : Ordinal.{u} :=
  if desHead rev s then Ordinal.typein (@WellOrderingRel (Sig Θ)) s
  else Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s
theorem typein_inj' : Function.Injective (Ordinal.typein (@WellOrderingRel (Sig Θ))) := fun a b h =>
  (Function.Embedding.apply_eq_iff_eq (Ordinal.typein WellOrderingRel).toEmbedding a b).mp h
theorem wcode_inj (rev : Experiment Θ) : Function.Injective (wcode (Θ := Θ) rev) := by
  intro a b h
  unfold wcode at h
  have hlt : ∀ s s' : Sig Θ, Ordinal.typein (@WellOrderingRel (Sig Θ)) s ≠
      Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' := by
    intro s s' he
    have h1 := Ordinal.typein_lt_type (@WellOrderingRel (Sig Θ)) s
    have h2 : Ordinal.type (@WellOrderingRel (Sig Θ)) ≤
        Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' :=
      le_self_add
    rw [← he] at h2
    exact absurd h1 (not_lt.2 h2)
  split_ifs at h with ha hb hb
  · exact typein_inj' h
  · exact absurd h (hlt a b)
  · exact absurd h.symm (hlt b a)
  · exact typein_inj' (add_left_cancel h)
abbrev RK := Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Ordinal.{u}))))))))
noncomputable def dd (rev : Experiment Θ) (s : Sig Θ) : ℕ := if desTail rev s = none then 1 else 0
noncomputable def cth (rev : Experiment Θ) (rk : ℕ → ℕ) (s : Sig Θ) : ℕ :=
  match desTail rev s with
  | none => 0
  | some o => rk o
noncomputable def key (rev : Experiment Θ) (rk : ℕ → ℕ) (N t : ℕ) (s : Sig Θ) : RK :=
  toLex (nDisc s, toLex (dd rev s, toLex (cth rev rk s, toLex (nStop s, toLex (exh t s,
    toLex (fl rev t s, toLex (c3 N t s, toLex (s.length, wcode rev s))))))))
theorem nDisc_append (s l : Sig Θ) : nDisc (s ++ l) = nDisc s + nDisc l := by
  simp [nDisc, List.filter_append]
theorem nStop_append (s l : Sig Θ) : nStop (s ++ l) = nStop s + nStop l := by
  simp [nStop, List.filter_append]
theorem desTail_append_none (rev : Experiment Θ) (s l : Sig Θ) (hl : l ≠ []) (hd : nDisc l = 0) :
    desTail rev (s ++ l) = none := by
  obtain ⟨a, r, hr⟩ : ∃ a r, l.reverse = a :: r := by
    cases h : l.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 h) hl
    | cons a r => exact ⟨a, r, rfl⟩
  have ha : a ∈ l := by rw [← List.mem_reverse, hr]; simp
  have hna : isDisc a = false := by
    by_contra hc
    have : 0 < nDisc l := by
      unfold nDisc
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨ha, by simpa using hc⟩)
    omega
  unfold desTail
  rw [List.reverse_append, hr]
  obtain ⟨k, act⟩ := a
  cases act with
  | exp σ o => rfl
  | stop => rfl
  | disc D => simp [isDisc] at hna
theorem exh_mono (t : ℕ) (s l : Sig Θ) : exh t s ≤ exh t (s ++ l) := by
  unfold exh
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso
    obtain ⟨ht, σ, o, hσ⟩ := h1
    exact h2 ⟨ht, σ, o, List.mem_append_left _ hσ⟩
  · exact Nat.zero_le _
  · exact le_refl _
theorem firstExp_append (t : ℕ) (s l : Sig Θ) (h : firstExp t s ≠ none) :
    firstExp t (s ++ l) = firstExp t s := by
  induction s with
  | nil => simp [firstExp] at h
  | cons a r ih =>
    match a with
    | (k, SAct.exp σ o) =>
      simp only [List.cons_append, firstExp] at h ⊢
      split_ifs with hk
      · rfl
      · rw [if_neg hk] at h; exact ih h
    | (k, SAct.stop) => simp only [List.cons_append, firstExp] at h ⊢; exact ih h
    | (k, SAct.disc D) => simp only [List.cons_append, firstExp] at h ⊢; exact ih h
theorem firstExp_of_mem (t : ℕ) (s : Sig Θ) (σ : Experiment Θ) (o : ℕ)
    (h : (t, SAct.exp σ o) ∈ s) : firstExp t s ≠ none := by
  induction s with
  | nil => simp at h
  | cons a r ih =>
    obtain ⟨k, act⟩ := a
    rcases List.mem_cons.1 h with h1 | h1
    · rw [← h1]; simp [firstExp]
    · cases act with
      | exp σ' o' =>
        simp only [firstExp]
        split_ifs with hk
        · simp
        · exact ih h1
      | stop => simp only [firstExp]; exact ih h1
      | disc D => simp only [firstExp]; exact ih h1
theorem exh_le_one (t : ℕ) (s : Sig Θ) : exh t s ≤ 1 := by
  unfold exh; split_ifs <;> omega
theorem fl_eq_of_exh (rev : Experiment Θ) (t : ℕ) (s l : Sig Θ) (h : exh t s = 1) :
    fl rev t (s ++ l) = fl rev t s := by
  have h' : exh t (s ++ l) = 1 := le_antisymm (exh_le_one _ _) (h ▸ exh_mono t s l)
  have hne : firstExp t s ≠ none := by
    unfold exh at h
    split_ifs at h with hc
    · obtain ⟨_, σ, o, hm⟩ := hc; exact firstExp_of_mem t s σ o hm
  unfold fl
  rw [h, h', firstExp_append t s l hne]
theorem fl_zero_of_exh (rev : Experiment Θ) (t : ℕ) (s : Sig Θ) (h : exh t s = 0) :
    fl rev t s = 0 := by
  unfold fl; rw [if_neg]; rw [h]; simp
theorem c3_mono (N t : ℕ) (s l : Sig Θ) : c3 N t s ≤ c3 N t (s ++ l) := by
  unfold c3
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; obtain ⟨e, he, he0⟩ := h1; exact h2 ⟨e, List.mem_append_left _ he, he0⟩
  · exact Nat.zero_le _
  · exact le_refl _
theorem key_mono (rev : Experiment Θ) (rk : ℕ → ℕ) (N t : ℕ) (s l : Sig Θ) (hl : l ≠ []) :
    key rev rk N t s < key rev rk N t (s ++ l) := by
  unfold key
  rw [nDisc_append]
  rcases Nat.eq_zero_or_pos (nDisc l) with hd | hd
  · rw [hd, add_zero, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
    have hdt := desTail_append_none rev s l hl hd
    have hdd : dd rev (s ++ l) = 1 := by unfold dd; rw [if_pos hdt]
    by_cases hs : desTail rev s = none
    · have hdd' : dd rev s = 1 := by unfold dd; rw [if_pos hs]
      have hc : cth rev rk s = 0 := by unfold cth; rw [hs]
      have hc' : cth rev rk (s ++ l) = 0 := by unfold cth; rw [hdt]
      rw [hdd, hdd', hc, hc', Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [nStop_append]
      rcases Nat.eq_zero_or_pos (nStop l) with hst | hst
      · rw [hst, add_zero, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
        rcases (exh_mono t s l).lt_or_eq with he | he
        · rw [Prod.Lex.toLex_lt_toLex]; left; exact he
        · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨he, ?_⟩
          have hfl : fl rev t (s ++ l) = fl rev t s := by
            rcases Nat.eq_zero_or_pos (exh t s) with h0 | h0
            · rw [fl_zero_of_exh rev t s h0, fl_zero_of_exh rev t _ (he ▸ h0)]
            · exact fl_eq_of_exh rev t s l (le_antisymm (exh_le_one _ _) h0)
          rw [hfl, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
          rcases (c3_mono N t s l).lt_or_eq with hc3 | hc3
          · rw [Prod.Lex.toLex_lt_toLex]; left; exact hc3
          · rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨hc3, ?_⟩
            rw [Prod.Lex.toLex_lt_toLex]; left
            simp only [List.length_append]; have := List.length_pos_iff.2 hl; omega
      · rw [Prod.Lex.toLex_lt_toLex]; left; omega
    · have hdd' : dd rev s = 0 := by unfold dd; rw [if_neg hs]
      rw [hdd, hdd', Prod.Lex.toLex_lt_toLex]; left; omega
  · rw [Prod.Lex.toLex_lt_toLex]; left; omega
theorem key_inj (rev : Experiment Θ) (rk : ℕ → ℕ) (N t t' : ℕ) (s s' : Sig Θ)
    (h : key rev rk N t s = key rev rk N t' s') : s = s' := by
  have h2 := congrArg (fun x => (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex (ofLex
    x).2).2).2).2).2).2).2).2) h
  simp only [key, ofLex_toLex] at h2
  exact wcode_inj rev h2
theorem key_share (rev : Experiment Θ) (rk : ℕ → ℕ) (N t t' : ℕ) (s : Sig Θ)
    (hs : ∀ e ∈ s, e.1 = 0) : key rev rk N t s = key rev rk N t' s := by
  have hexh : ∀ t, exh t s = 0 := by
    intro t
    unfold exh
    rw [if_neg]
    rintro ⟨ht, σ, o, hσ⟩
    have := hs _ hσ
    simp at this; omega
  have hc3 : ∀ t, c3 N t s = 0 := by
    intro t; unfold c3; rw [if_neg]; rintro ⟨e, he, h0⟩; exact h0 (hs e he)
  simp only [key, hexh, hc3, fl_zero_of_exh rev _ s (hexh _)]
noncomputable def rank (rev : Experiment Θ) (rk : ℕ → ℕ) (N : ℕ) : GenRank Θ RK where
  κ' := key rev rk N
  inj t t' s s' h := key_inj rev rk N t t' s s' h
  mono t s l hl := key_mono rev rk N t s l hl
  share t t' s hs := key_share rev rk N t t' s hs
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
open MeasureTheory
namespace SelectiveDisclosure
namespace Infra
open Play
attribute [local instance] measPlay
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
variable {E} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}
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
noncomputable def post (E : Environment Θ A) (hν : IsCPS p ν) (h : Hist Θ) : Belief Θ := by
  classical
  exact if hR : (recvInfo p h).Nonempty then ⟨recvBelief ν p h, recvBelief_simplex hν hR⟩
    else ⟨E.π0, prior_simplex E⟩
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace SelectiveDisclosure
namespace Infra
section General
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]
end General
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
theorem coord_abs_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩
end Infra
end SelectiveDisclosure
end
section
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
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace Infra
variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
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
theorem jensen_trunc {G : (Θ → ℝ) → ℝ} (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G)
    {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s * G (postOf μ e s) +
      (1 - ∑ s ∈ Finset.range n, probOut μ e s) * G (remB μ e n) ≤ G μ := by
  classical
  set m := ∑ s ∈ Finset.range n, probOut μ e s with hm
  have hm1 : m ≤ 1 := sum_probOut_le hμ e n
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace LP
open Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)
def Obedient (J : Θ → Option A → ℝ) : Prop :=
  ∀ a a' : A, 0 ≤ ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a')
def jointSet (b : Θ → ℝ) : Set (Θ → Option A → ℝ) :=
  {J | (∀ θ o, 0 ≤ J θ o) ∧ (∀ θ, ∑ o, J θ o = b θ) ∧ Obedient E J}
def val (v : ℝ) : Option A → ℝ
  | some a => E.us a
  | none => v
noncomputable def lpObj (v : ℝ) (J : Θ → Option A → ℝ) : ℝ := ∑ θ, ∑ o, J θ o * val E v o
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
theorem exists_state_act [Nonempty A] (θ : Θ) :
    ∃ a ∈ E.Astar (Pi.single θ 1), E.us a = E.uState θ := uBar_mem E _
theorem recvPayoff_single (θ : Θ) (a : A) : E.recvPayoff (Pi.single θ 1) a = E.ur θ a := by
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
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
def mass (J : Θ → Option A → ℝ) (o : Option A) : ℝ := ∑ θ, J θ o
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
def Desig (hs : Hist Θ) (x' : Experiment Θ × ℕ) (g : Hist Θ) : Prop :=
  hs = x' :: (g ++ [(zexp E v0 (x' :: g), 1)]) ∧ g ≠ [] ∧ x'.1 ≠ σE ∧ ¬ Revealed (x' :: g) ∧
    ¬ Case2 E (v0 x') (St (x' :: g))
open Classical in
noncomputable def decode (E : Environment Θ A) (s : ℕ) : Θ :=
  if h : ∃ θ, code θ = s then Classical.choose h else E.prior.support_nonempty.choose
noncomputable def mixD (c : ℝ) : PMF (Finset ℕ) :=
  (bern c).map fun o => if o = 1 then (∅ : Finset ℕ) else {1}
open Classical in
noncomputable def argD (hs : Hist Θ) : Finset ℕ :=
  if ∀ D ∈ (Finset.Icc 1 (hs.length - 1)).powerset, Rt E v0 (disclosed hs D) ≤ vOf v0 hs then ∅
  else Classical.choose ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
    (fun D => Rt E v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)
theorem mixD_support {c : ℝ} {D : Finset ℕ} (h : mixD c D ≠ 0) : D = ∅ ∨ D = {1} := by
  unfold mixD at h
  rw [← PMF.mem_support_iff, PMF.support_map] at h
  obtain ⟨o, -, rfl⟩ := h
  by_cases ho : o = 1
  · left; simp [ho]
  · right; simp [ho]
theorem pure_ne {X : Type*} {a b : X} (h : (PMF.pure a) b ≠ 0) : b = a := by
  by_contra hc; exact h (by simp [PMF.pure_apply, hc])
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A)
theorem uBar_attained (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π :=
  ((Set.toFinite _).image _).isClosed.csSup_mem ((Bridge.astar_ne E π).image E.us)
    ((Set.toFinite _).image _).bddAbove
noncomputable def bestU (π : Θ → ℝ) : A := Classical.choose (uBar_attained E π)
theorem bestU_mem (π : Θ → ℝ) : bestU E π ∈ E.Astar π := (Classical.choose_spec (uBar_attained E π)).1
theorem us_bestU (π : Θ → ℝ) : E.us (bestU E π) = E.uBar π :=
  (Classical.choose_spec (uBar_attained E π)).2
variable (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
theorem recvValue_pure (α : ReceiverStrategy Θ A) (h : Hist Θ) (a : A) (hα : α h = PMF.pure a) :
    recvValue E α h = E.us a := by
  unfold recvValue
  rw [hα]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u v
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
noncomputable def lik (θ : Θ) (h : Hist Θ) : ENNReal := (h.map fun x => x.1 θ x.2).prod
noncomputable def stratStep (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * stratStep G t (pre ++ [y]) ys
noncomputable def stratPath (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * stratStep G t [x0] r
theorem stepProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys = lik θ ys * stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb, stratStep, lik]
  | cons y ys ih =>
    intro pre
    simp only [stepProb, stratStep, ih, lik, List.map_cons, List.prod_cons]
    ring
theorem pathProb_eq (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h = lik θ h * stratPath G t h := by
  cases h with
  | nil => simp [pathProb, stratPath, lik]
  | cons x0 r =>
    simp only [pathProb, stratPath, stepProb_eq, lik, List.map_cons, List.prod_cons]
    ring
noncomputable def stratF (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratPath G t hs * (if hs.length ≤ t then G.next t hs none else 1) * G.disclose t hs D
theorem playLaw_factor (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : P ∈ feasibleSet p) :
    playLaw E p G P = E.prior P.θ * p P.t * lik P.θ P.hs * stratF G P.t P.hs P.D := by
  rw [playLaw_node E p G P.θ P.t P.hs hP.2.1 hP.2.2.1 P rfl rfl (List.prefix_refl _),
    pathProb_eq, stratF]
  split_ifs with hl
  · rw [nodeLaw_stop G P.θ P.t P.hs hl P rfl rfl rfl]; ring
  · rw [nodeLaw_full G P.θ P.t P.hs (by have := hP.2.2.1; omega) P rfl rfl rfl]; ring
noncomputable def devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  prefDevs G t hs ++ stopDevs G t hs ++ discDevs G t hs D
theorem devs_eq (G : SenderStrategy Θ) (P : Play Θ) : devs G P = devsQ G P.t P.hs P.D := rfl
noncomputable def Fd (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : ENNReal :=
  stratF (forced G (devsQ G t hs D)) t hs D
def Feas0 (p : PMF ℕ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Prop :=
  p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ D ⊆ Finset.Icc 1 (hs.length - 1)
theorem lik_eq_zero {θ : Θ} {hs : Hist Θ} (h : ¬ ∀ x ∈ hs, x.1 θ x.2 ≠ 0) : lik θ hs = 0 := by
  push_neg at h
  obtain ⟨x, hx, h0⟩ := h
  unfold lik
  rw [List.prod_eq_zero_iff]
  exact List.mem_map.2 ⟨x, hx, h0⟩
theorem tsum_play_theta (f : Play Θ → ENNReal) (θ : Θ) :
    ∑' P, {P : Play Θ | P.θ = θ}.indicator f P =
      ∑' q : ℕ × Hist Θ × Finset ℕ, f ⟨θ, q.1, q.2.1, q.2.2⟩ := by
  let e : Play Θ ≃ Θ × (ℕ × Hist Θ × Finset ℕ) :=
    ⟨fun P => (P.θ, P.t, P.hs, P.D), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun P => rfl, fun q => rfl⟩
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  rw [tsum_eq_single θ]
  · refine tsum_congr fun q => ?_
    rw [Set.indicator_of_mem (show e.symm (θ, q) ∈ {P : Play Θ | P.θ = θ} from rfl)]; rfl
  · intro a ha
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    rw [Set.indicator_of_notMem]
    exact ha
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem genLex_S_theta (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (X : Set (Play Θ)) (T : Set (ℕ × Hist Θ × Finset ℕ)) (θ : Θ) (k : K)
    (hX : ∀ q : ℕ × Hist Θ × Finset ℕ, (∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0) →
      ((⟨θ, q.1, q.2.1, q.2.2⟩ : Play Θ) ∈ X ↔ q ∈ T)) :
    (genLex E p G R).S (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k) =
      E.prior θ * ∑' q : ℕ × Hist Θ × Finset ℕ,
        {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}.indicator
          (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q := by
  unfold LexData.S
  have h1 : ∀ P, (X ∩ {P | P.θ = θ} ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P =
      {P : Play Θ | P.θ = θ}.indicator
        (fun P => (X ∩ (genLex E p G R).cls k).indicator (genLex E p G R).w P) P := by
    intro P
    by_cases hθ : P.θ = θ
    · rw [Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ} from hθ)]
      by_cases hm : P ∈ X ∩ (genLex E p G R).cls k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_inter (Set.mem_inter hm.1 hθ) hm.2)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem]
        exact fun h => hm ⟨h.1.1, h.2⟩
    · rw [Set.indicator_of_notMem (show P ∉ {P : Play Θ | P.θ = θ} from hθ),
        Set.indicator_of_notMem]
      exact fun h => hθ h.1.2
  rw [tsum_congr h1, tsum_play_theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  obtain ⟨t, hs, D⟩ := q
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · have hXq := hX (t, hs, D) hpos
    by_cases hm : (⟨θ, t, hs, D⟩ : Play Θ) ∈ X ∩ (genLex E p G R).cls k
    · rw [Set.indicator_of_mem hm]
      have hF : (⟨θ, t, hs, D⟩ : Play Θ) ∈ feasibleSet p := hm.2.1
      have hk := hm.2.2
      rw [Set.indicator_of_mem]
      · show playLaw E p (forced G (devs G _)) _ = _
        rw [playLaw_factor E p _ _ hF]
        simp only [Fd, devs_eq]; ring
      · exact ⟨hXq.1 hm.1, ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hk⟩
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem, mul_zero]
      rintro ⟨hT, hf, hk⟩
      exact hm ⟨hXq.2 hT, ⟨hf.1, hf.2.1, hf.2.2.1, hpos, hf.2.2.2⟩, hk⟩
  · rw [Set.indicator_of_notMem (fun hm => hpos hm.2.1.2.2.2.1)]
    by_cases hq : (t, hs, D) ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ T ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = k}
    · rw [Set.indicator_of_mem hq]; simp [lik_eq_zero hpos]
    · rw [Set.indicator_of_notMem hq, mul_zero]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u v
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem LexData.S_split_theta {p : PMF ℕ} (L : LexData Θ K p) (X : Set (Play Θ)) :
    L.S X = ∑ θ, L.S (X ∩ {P | P.θ = θ}) := by
  unfold LexData.S
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun P => ?_
  rw [Finset.sum_eq_single P.θ]
  · by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ X ∩ {P_1 : Play Θ | P_1.θ = P.θ} from ⟨hP, rfl⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (fun h => hP h.1)]
  · intro θ _ hθ
    exact Set.indicator_of_notMem (fun h => hθ h.2.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h
theorem LexData.recvBelief_eq {p : PMF ℕ} (L : LexData Θ K p) (prior : Θ → ENNReal) (h : Hist Θ)
    (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P)
    (W : Θ → ENNReal)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = prior θ * W θ) (θ : Θ) :
    recvBelief L.nu p h θ = ((prior θ * W θ) / ∑ θ', prior θ' * W θ').toReal := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  unfold recvBelief
  rw [L.nu_eq _ _ hB, L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1),
    hW θ, L.S_split_theta (recvInfo p h ∩ L.cls k)]
  congr 2
  refine Finset.sum_congr rfl fun θ' _ => ?_
  rw [← hW θ']
  congr 1
  ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
theorem lik_toReal (θ : Θ) (h : Hist Θ) :
    (lik θ h).toReal = (h.map fun x => ((x.1 θ) x.2).toReal).prod := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons, ENNReal.toReal_mul] at ih ⊢
    rw [ih]
theorem lik_ne_top (θ : Θ) (h : Hist Θ) : lik θ h ≠ ⊤ := by
  induction h with
  | nil => simp [lik]
  | cons x r ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ih
theorem LexData.recvBelief_naive (E : Environment Θ A) {p : PMF ℕ} (L : LexData Θ K p)
    (h : Hist Θ) (k : K) (hk : ∃ P ∈ recvInfo p h, L.κ P = k)
    (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (H : Hist Θ) (c : ENNReal) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤)
    (hW : ∀ θ, L.S (recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k) = E.prior θ * (lik θ H * c))
    (θ : Θ) : recvBelief L.nu p h θ = naiveBelief E H θ := by
  rw [L.recvBelief_eq E.prior h k hk hmin _ hW θ]
  have hfin : ∀ θ, E.prior θ * lik θ H ≠ ⊤ := fun θ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (lik_ne_top θ H)
  have h1 : ∀ θ, E.prior θ * (lik θ H * c) = E.prior θ * lik θ H * c := fun θ => by ring
  simp only [h1]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hc0 hct, ENNReal.toReal_div,
    ENNReal.toReal_sum (fun θ _ => hfin θ)]
  unfold naiveBelief naiveLik
  simp only [ENNReal.toReal_mul, lik_toReal, Environment.π0]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
theorem decode_code (θ : Θ) : decode E (code θ) = θ := by
  unfold decode
  have h : ∃ θ', code θ' = code θ := ⟨θ, rfl⟩
  rw [dif_pos h]
  exact code_inj (Classical.choose_spec h)
theorem mixD_empty {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : mixD c ∅ = ENNReal.ofReal c := by
  unfold mixD
  rw [PMF.map_apply]
  rw [tsum_eq_single 1]
  · simp [bern_one h0 h1]
  · intro o ho
    simp [ho]
theorem revealed_rev {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : x'.1 θ x'.2 ≠ 0) :
    Revealed [x', (revE, code θ)] := by
  refine ⟨θ, ?_⟩
  ext θ'
  simp only [Finset.mem_singleton, mem_St, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨-, h⟩; exact code_inj (revE_ne h).symm
  · rintro rfl; exact ⟨hθ, by simp [revE, PMF.pure_apply]⟩
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A)
theorem simplex_single {θ : Θ} {μ : Θ → ℝ} (h : SuppIn {θ} μ) : μ = Pi.single θ 1 := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := h
  have hz : ∀ θ', θ' ≠ θ → μ θ' = 0 := fun θ' hθ' => by
    by_contra hc; have := hs θ' hc; simp at this; exact hθ' this
  have hθ : μ θ = 1 := by
    rw [← h1, Finset.sum_eq_single θ (fun b _ hb => hz b hb) (by simp)]
  funext θ'
  by_cases h : θ' = θ
  · subst h; simp [hθ]
  · simp [h, hz θ' h]
theorem St_nonempty_of_recv {p : PMF ℕ} {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    (St h).Nonempty := by
  obtain ⟨P, hP⟩ := hne
  refine ⟨P.θ, mem_St.2 fun x hx => hP.1.2.2.2.1 x ?_⟩
  rw [← hP.2] at hx
  exact mem_of_mem_disclosed hx
variable (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
theorem singleton_of_sub_code {S : Finset Θ} {s : ℕ} (hS : S.Nonempty)
    (h : S ⊆ {θ | code θ = s}.toFinset) : ∃ θ, S = {θ} := by
  obtain ⟨θ, hθ⟩ := hS
  refine ⟨θ, Finset.eq_singleton_iff_unique_mem.2 ⟨hθ, fun θ' hθ' => ?_⟩⟩
  have a := h hθ; have b := h hθ'
  simp only [Set.mem_toFinset, Set.mem_setOf_eq] at a b
  exact code_inj (b.trans a.symm)
theorem revealed_of_revE {h : Hist Θ} {s : ℕ} (hS : (St (h ++ [(revE, s)])).Nonempty) :
    Revealed (h ++ [(revE, s)]) :=
  singleton_of_sub_code hS (St_append_revE h s)
theorem disclosed_all' (hs : Hist Θ) (D : Finset ℕ) (hD : Finset.Icc 1 (hs.length - 1) ⊆ D) :
    disclosed hs D = hs := by
  cases hs with
  | nil => rfl
  | cons y rest =>
    simp only [disclosed, List.cons.injEq, true_and]
    have : (rest.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) = rest.zipIdx 1 := by
      rw [List.filter_eq_self]
      intro z hz
      have h1 := List.le_snd_of_mem_zipIdx hz
      have h2 := List.snd_lt_add_of_mem_zipIdx hz
      simp only [decide_eq_true_eq]
      apply hD
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc]
      omega
    rw [this, List.zipIdx_map_fst]
theorem disclosed_empty (y : Experiment Θ × ℕ) (r : Hist Θ) : disclosed (y :: r) ∅ = [y] := by
  simp [disclosed]
noncomputable def Hd (x' : Experiment Θ × ℕ) (g : Hist Θ) : Hist Θ :=
  x' :: (g ++ [(zexp E v0 (x' :: g), 1)])
section Desig
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2
end Desig
section Desig2
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2
end Desig2
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
section Desig3
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
  (hc2 : ¬ Case2 E (v0 x') (St (x' :: g)))
include hx hg hnr hS hc2
end Desig3
end Unb
end SelectiveDisclosure
end
section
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
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
theorem recvInfo_sub (p : PMF ℕ) (h : Hist Θ) : recvInfo p h ⊆ feasibleSet p :=
  fun _ hP => hP.1
theorem recvBelief_zero_of (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) (θ : Θ) (x : Experiment Θ × ℕ) (hx : x ∈ h)
    (h0 : x.1 θ x.2 = 0) : recvBelief ν p h θ = 0 := by
  unfold recvBelief
  rw [cps_inter hν (recvInfo_sub p h) hne]
  have : {P : Play Θ | P.θ = θ} ∩ recvInfo p h = ∅ := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hθ hP
    have hxs : x ∈ P.hs := by
      have := hP.2
      rw [← this] at hx
      exact mem_of_mem_disclosed hx
    exact hP.1.2.2.2.1 x hxs (hθ ▸ h0)
  rw [this, hν.empty _ (recvInfo_sub p h) hne, ENNReal.toReal_zero]
theorem recvBelief_sum (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) : ∑ θ, recvBelief ν p h θ = 1 := by
  unfold recvBelief
  have hB := recvInfo_sub p h
  have hfin : ∀ θ ∈ (Finset.univ : Finset Θ), ν (recvInfo p h) {P | P.θ = θ} ≠ ⊤ :=
    fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
  rw [← ENNReal.toReal_sum hfin]
  have hU : (Set.univ : Set (Play Θ)) = ⋃ θ ∈ (Finset.univ : Finset Θ), {P | P.θ = θ} := by
    ext P; simp
  have hsum : ν (recvInfo p h) (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) =
      ∑ θ, ν (recvInfo p h) {P | P.θ = θ} := by
    rw [← cpsM_apply hν hB hne]
    rw [measure_biUnion_finset]
    · simp only [cpsM_apply hν hB hne]
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun P ha hb => hab (ha.symm.trans hb)
    · intro θ _; exact mset _
  rw [← hsum, ← hU, hν.univ _ hB hne, ENNReal.toReal_one]
theorem recvBelief_simplex_support (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν)
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ ∧
      ∀ θ, recvBelief ν p h θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0 :=
  ⟨⟨fun θ => ENNReal.toReal_nonneg, recvBelief_sum p ν hν h hne⟩,
    fun θ hθ x hx h0 => hθ (recvBelief_zero_of p ν hν h hne θ x hx h0)⟩
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
noncomputable def v0L : Experiment Θ × ℕ → ℝ := fun x' => ∑ a, (lx x' a).toReal * E.us a
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
theorem disclosed_inter (hs : Hist Θ) (D : Finset ℕ) :
    disclosed hs D = disclosed hs (D ∩ Finset.Icc 1 (hs.length - 1)) := by
  cases hs with
  | nil => rfl
  | cons y r =>
    simp only [disclosed, List.cons.injEq, true_and]
    congr 1
    apply List.filter_congr
    intro z hz
    have h1 := List.le_snd_of_mem_zipIdx hz
    have h2 := List.snd_lt_add_of_mem_zipIdx hz
    simp only [Finset.mem_inter, Finset.mem_Icc, List.length_cons, Nat.add_sub_cancel,
      decide_eq_decide]
    constructor
    · intro h; exact ⟨h, by omega, by omega⟩
    · intro h; exact h.1
theorem St_disclosed (hs : Hist Θ) (D : Finset ℕ) : St hs ⊆ St (disclosed hs D) :=
  St_mono fun x hx => mem_of_mem_disclosed hx
theorem recv_nonempty_of {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs) (D : Finset ℕ) :
    (recvInfo p (disclosed hs D)).Nonempty := by
  refine ⟨⟨θ, t, hs, D ∩ Finset.Icc 1 (hs.length - 1)⟩,
    ⟨hpt, hne, hlen, mem_St.1 hθ, Finset.inter_subset_right⟩, (disclosed_inter hs D).symm⟩
theorem disclosed_cons (y : Experiment Θ × ℕ) (r : Hist Θ) (D : Finset ℕ) :
    ∃ g, disclosed (y :: r) D = y :: g := ⟨_, rfl⟩
section Off
variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
include hA1 hunb
end Off
theorem mixD_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : mixD c {1} = ENNReal.ofReal (1 - c) := by
  unfold mixD
  rw [PMF.map_apply]
  rw [tsum_eq_single 2]
  · simp [bern_two h0 h1]
  · intro o ho
    by_cases h1' : o = 1
    · subst h1'; simp
    · simp only [h1', if_false, if_true]
      rw [bern_other h1' ho]
section Off2
variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
  (hc : ∀ x' θ, 0 ≤ cc x' θ ∧ cc x' θ ≤ 1)
  (hfp1 : ∀ x' θ, x'.1 ≠ σE → E.uState θ < v0L E lx x' → cc x' θ = 1)
  (hfp0 : ∀ x' θ, x'.1 ≠ σE → v0L E lx x' < E.uState θ → cc x' θ = 0)
  (hv0rev : ∀ x' θ, x'.1 ≠ σE → St [x'] = {θ} → v0L E lx x' = E.uState θ)
include hA1 hunb hc hfp1 hfp0 hv0rev
end Off2
theorem argD_max (v0 : Experiment Θ × ℕ → ℝ) (y : Experiment Θ × ℕ) (r : Hist Θ) :
    ∀ D ∈ (Finset.Icc 1 ((y :: r).length - 1)).powerset,
      Rt E v0 (disclosed (y :: r) D) ≤ Rt E v0 (disclosed (y :: r) (argD E v0 (y :: r))) := by
  intro D hD
  unfold argD
  split_ifs with h
  · rw [disclosed_empty]
    simp only [Rt, List.length_singleton, if_true]
    exact h D hD
  · exact (Classical.choose_spec ((Finset.Icc 1 ((y :: r).length - 1)).powerset.exists_max_image
      (fun D => Rt E v0 (disclosed (y :: r) D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2 D hD
section Off3
variable (hA1 : E.Assumption1) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0)
include hA1 hunb
end Off3
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
theorem naiveBelief_pos {x : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∈ St [x]) :
    0 < naiveBelief E [x] θ := by
  unfold naiveBelief
  have h1 := naiveLik_pos E [x] θ (mem_St.1 hθ)
  refine div_pos h1 (lt_of_lt_of_le h1 ?_)
  exact Finset.single_le_sum (fun θ' _ => naiveLik_nonneg E [x] θ') (Finset.mem_univ θ)
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem disc_optimal (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs σs' : SenderStrategy Θ)
    (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) (hb : ∀ θ, 0 ≤ b θ)
    (hopt : ∀ D, σs.disclose t hs D ≠ 0 → ∀ D',
      recvValue E α (disclosed hs D') ≤ recvValue E α (disclosed hs D)) :
    contValueDisc E σs' α t hs b ≤ contValueDisc E σs α t hs b := by
  obtain ⟨D0, hD0⟩ := (σs.disclose t hs).support_nonempty
  set V := recvValue E α (disclosed hs D0)
  have hσ : expect (σs.contDisc t hs) (recvValue E α) = V := by
    unfold SenderStrategy.contDisc
    rw [expect_map _ _ (bdd_recvValue E α)]
    rw [expect_congr _ (g := fun _ => V)]
    · exact expect_const _ _
    · intro D hD
      exact le_antisymm (hopt D0 hD0 D) (hopt D hD D0)
  have hσ' : expect (σs'.contDisc t hs) (recvValue E α) ≤ V := by
    unfold SenderStrategy.contDisc
    rw [expect_map _ _ (bdd_recvValue E α)]
    calc expect (σs'.disclose t hs) (recvValue E α ∘ disclosed hs)
        ≤ expect (σs'.disclose t hs) (fun _ => V) :=
          expect_mono _ (by obtain ⟨C, hC⟩ := bdd_recvValue E α; exact ⟨C, fun D => hC _⟩)
            ⟨|V|, fun _ => le_refl _⟩
            (fun D _ => hopt D0 hD0 D)
      _ = V := expect_const _ _
  unfold contValueDisc
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [hσ]
  exact mul_le_mul_of_nonneg_left hσ' (hb θ)
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
variable {E p σE lx cc}
theorem addRun_of_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) {h : Hist Θ}
    (hs : G.next t h = PMF.pure none) : ∀ n, G.addRun θ t n h = PMF.pure h := by
  intro n
  cases n with
  | zero => rfl
  | succ m => simp only [SenderStrategy.addRun, hs, PMF.pure_bind]
theorem contExp_full (G : SenderStrategy Θ) (θ : Θ) {t : ℕ} {h : Hist Θ} (hlen : h.length = t + 1) :
    G.contExp θ t h = G.contDisc t h := by
  unfold SenderStrategy.contExp
  rw [hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}
theorem disc_of_belief {ν : ConditionalLaw (Play Θ)} (hcps : IsCPS p ν) {t : ℕ} {hs : Hist Θ}
    (hS : (senderDiscInfo p t hs).Nonempty) {θ : Θ} (hb : senderDiscBelief ν p t hs θ ≠ 0) :
    p t ≠ 0 ∧ hs ≠ [] ∧ hs.length ≤ t + 1 ∧ θ ∈ St hs := by
  by_cases hN : (discSet p θ t hs).Nonempty
  · obtain ⟨P, ⟨hF, hθ, ht, rfl⟩⟩ := hN
    subst hθ ht
    obtain ⟨hp, hne, hl, hpos, -⟩ := hF
    exact ⟨hp, hne, hl, mem_St.2 hpos⟩
  · exfalso; apply hb
    rw [Set.not_nonempty_iff_eq_empty] at hN
    unfold senderDiscBelief
    rw [hN, hcps.empty _ (fun P hP => hP.1) hS]; rfl
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}
theorem expect_bern {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : ℕ → ℝ) :
    expect (bern c) g = c * g 1 + (1 - c) * g 2 := by
  unfold expect
  rw [tsum_eq_sum (s := {1, 2}) (fun o ho => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    simp [bern_other ho.1 ho.2])]
  rw [Finset.sum_pair (by norm_num), bern_one h0 h1, bern_two h0 h1, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]
theorem disclosed_single' (x : Experiment Θ × ℕ) (D : Finset ℕ) : disclosed [x] D = [x] := by
  simp [disclosed]
end Unb
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
section Regions
variable (E : Environment Θ A)
noncomputable def akey (a : A) : ℝ ×ₗ ℕ := toLex (E.us a, ((Fintype.equivFin A) a : ℕ))
theorem akey_inj : Function.Injective (akey E) := by
  intro a a' h
  have h2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  simp only [akey, ofLex_toLex] at h2
  exact (Fintype.equivFin A).injective (Fin.ext h2)
theorem akey_lt_of_us_lt {a a' : A} (h : E.us a < E.us a') : akey E a < akey E a' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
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
noncomputable def mass (a : A) : ENNReal := (σ : Measure (Belief Θ)) (region E a)
theorem sum_mass : ∑ a, mass E σ a = 1 := by
  unfold mass
  have := measure_biUnion_finset (μ := (σ : Measure (Belief Θ))) (s := Finset.univ)
    (f := region E) ((region_disjoint E).set_pairwise _) (fun a _ => measurableSet_region E a)
  rw [← this]; simp only [Finset.mem_univ, Set.iUnion_true]; rw [iUnion_region, measure_univ]
theorem mass_ne_top (a : A) : mass E σ a ≠ ⊤ := measure_ne_top _ _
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
noncomputable def massPMF : PMF A := PMF.ofFintype (mass E σ) (sum_mass E σ)
theorem massPMF_apply (a : A) : massPMF E σ a = mass E σ a := rfl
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
section Real
variable [Nonempty A] (E : Environment Θ A) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
  (σ : ProbabilityMeasure (Belief Θ)) (hσ : IsSplitOf μ σ)
theorem map_inj_apply {X Y : Type*} {f : X → Y} (hf : Function.Injective f) (q : PMF X) (x : X) :
    (q.map f) (f x) = q x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    rw [if_neg (hf.ne hy).symm]
end Real
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
theorem naiveLik_single (E : Environment Θ A) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E [x] θ = E.π0 θ * (x.1 θ x.2).toReal := by
  simp [naiveLik]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}
theorem abs_uState_le (E : Environment Θ A) (θ : Θ) : |E.uState θ| ≤ usBound E :=
  abs_uBar_le E _
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
section Real
variable (E : Environment Θ A) {σstar : ProbabilityMeasure (Belief Θ)}
  (hA2 : E.IsUniqueOptimal σstar)
end Real
section Payoff
variable {E : Environment Θ A} {p : PMF ℕ} {σE : Experiment Θ} {lx : Experiment Θ × ℕ → PMF A}
  {cc : Experiment Θ × ℕ → Θ → ℝ}
end Payoff
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
section FP
variable (E : Environment Θ A) (p : PMF ℕ)
theorem naiveLik_nonneg (x' : Experiment Θ × ℕ) (θ : Θ) : 0 ≤ naiveLik E [x'] θ := by
  rw [naiveLik_single]
  exact mul_nonneg ((prior_simplex E).1 θ) ENNReal.toReal_nonneg
variable {p}
end FP
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
section Main
variable {E : Environment Θ A} {p : PMF ℕ} {σstar : ProbabilityMeasure (Belief Θ)}
end Main
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (v0 : Experiment Θ × ℕ → ℝ) (σE : Experiment Θ)
  (cc : Experiment Θ × ℕ → Θ → ℝ)
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
open MeasureTheory
namespace SelectiveDisclosure
namespace Unb
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
section Skeptic
variable (E : Environment Θ A)
theorem naiveLik_pos {x' : Experiment Θ × ℕ} {θ : Θ} (hθ : θ ∈ St [x']) : 0 < naiveLik E [x'] θ := by
  rw [naiveLik_single]
  refine mul_pos (ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _))
    (ENNReal.toReal_pos (mem_St.1 hθ x' (by simp)) (PMF.apply_ne_top _ _))
end Skeptic
section Main0
variable {E : Environment Θ A} {p : PMF ℕ} {σstar : ProbabilityMeasure (Belief Θ)}
end Main0
end Unb
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)
open Classical in
noncomputable def uRank (θ : Θ) : ℕ :=
  (Finset.univ.filter fun θ' => E.uState θ' < E.uState θ).card * Fintype.card Θ +
    (Fintype.equivFin Θ θ : ℕ)
theorem uRank_inj : Function.Injective (uRank E) := by
  intro a b h
  unfold uRank at h
  have ha : (Fintype.equivFin Θ a : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ a).2
  have hb : (Fintype.equivFin Θ b : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ b).2
  have hfin : (Fintype.equivFin Θ a : ℕ) = Fintype.equivFin Θ b := by
    have := congrArg (· % Fintype.card Θ) h
    simp only [Nat.mul_add_mod_of_lt ha, Nat.mul_add_mod_of_lt hb] at this
    exact this
  exact (Fintype.equivFin Θ).injective (Fin.ext hfin)
theorem uRank_lt {a b : Θ} (h : E.uState a < E.uState b) : uRank E a < uRank E b := by
  classical
  unfold uRank
  have hsub : (Finset.univ.filter fun θ' => E.uState θ' < E.uState a) ⊂
      (Finset.univ.filter fun θ' => E.uState θ' < E.uState b) := by
    refine Finset.ssubset_iff_of_subset (fun θ hθ => ?_) |>.2 ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢; linarith
    · simp [h]
    · simp
  have hc := Finset.card_lt_card hsub
  have ha : (Fintype.equivFin Θ a : ℕ) < Fintype.card Θ := (Fintype.equivFin Θ a).2
  have : (Finset.univ.filter fun θ' => E.uState θ' < E.uState a).card * Fintype.card Θ +
      Fintype.card Θ ≤ (Finset.univ.filter fun θ' => E.uState θ' < E.uState b).card *
      Fintype.card Θ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  omega
theorem uState_le_of_uRank_le {a b : Θ} (h : uRank E a ≤ uRank E b) : E.uState a ≤ E.uState b := by
  by_contra hc
  push_neg at hc
  have := uRank_lt E hc
  omega
open Classical in
noncomputable def thG (h : Hist Θ) : Θ :=
  if hne : (St h).Nonempty then Classical.choose (Finset.exists_min_image (St h) (uRank E) hne)
  else E.prior.support_nonempty.choose
theorem thG_spec {h : Hist Θ} (hne : (St h).Nonempty) :
    thG E h ∈ St h ∧ ∀ θ ∈ St h, uRank E (thG E h) ≤ uRank E θ := by
  unfold thG; rw [dif_pos hne]
  exact Classical.choose_spec (Finset.exists_min_image (St h) (uRank E) hne)
theorem thG_le {h : Hist Θ} (hne : (St h).Nonempty) {θ : Θ} (hθ : θ ∈ St h) :
    E.uState (thG E h) ≤ E.uState θ :=
  uState_le_of_uRank_le E ((thG_spec E hne).2 θ hθ)
theorem thG_of_single {h : Hist Θ} {θ : Θ} (hS : St h = {θ}) : thG E h = θ := by
  have hne : (St h).Nonempty := by rw [hS]; simp
  have := (thG_spec E hne).1
  rw [hS] at this; simpa using this
noncomputable def ocode (Θ : Type u) [Fintype Θ] (o : Option A) : ℕ :=
  Fintype.card Θ + 3 + (Fintype.equivFin (Option A) o : ℕ)
theorem ocode_inj : Function.Injective (ocode (A := A) Θ) := by
  intro a b h
  unfold ocode at h
  exact (Fintype.equivFin (Option A)).injective (Fin.ext (by omega))
theorem code_lt_ocode (θ : Θ) (o : Option A) : code θ < ocode Θ o := by
  unfold code ocode
  have := (Fintype.equivFin Θ θ).2
  omega
open Classical in
noncomputable def odecode (Θ : Type u) [Fintype Θ] (s : ℕ) : Option A :=
  if h : ∃ o, ocode Θ o = s then Classical.choose h else none
theorem odecode_ocode (o : Option A) : odecode Θ (ocode Θ o) = o := by
  unfold odecode
  have h : ∃ o', ocode Θ o' = ocode Θ o := ⟨o, rfl⟩
  rw [dif_pos h]
  exact ocode_inj (Classical.choose_spec h)
open Classical in
noncomputable def vecPMF (w : Option A → ℝ) : PMF (Option A) :=
  if h : (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1 then
    PMF.ofFintype (fun o => ENNReal.ofReal (w o)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => h.1 o), h.2, ENNReal.ofReal_one])
  else PMF.pure none
theorem vecPMF_apply {w : Option A → ℝ} (h : (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1) (o : Option A) :
    vecPMF w o = ENNReal.ofReal (w o) := by
  unfold vecPMF; rw [dif_pos h]; rfl
noncomputable def ejE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : Experiment Θ :=
  fun θ => (vecPMF fun o => J θ o / b θ).map (ocode Θ)
noncomputable def unifE : Experiment Θ := fun _ => PMF.pure 0
include E in
theorem ejE_ne_revE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : ejE J b ≠ (revE : Experiment Θ) := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : revE θ (code θ) ≠ 0 := by simp [revE]
  rw [← h1] at h2
  unfold ejE at h2
  rw [PMF.map_apply] at h2
  obtain ⟨o, ho⟩ : ∃ o, (if code θ = ocode Θ o then
      (vecPMF fun o => J θ o / b θ) o else 0) ≠ 0 := by
    by_contra hc; push_neg at hc
    exact h2 (ENNReal.tsum_eq_zero.2 fun o => by convert hc o)
  split_ifs at ho with hc
  · exact absurd hc (Nat.ne_of_lt (code_lt_ocode θ o))
  · exact ho rfl
include E in
theorem unifE_ne_revE : (unifE : Experiment Θ) ≠ revE := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : unifE θ 0 ≠ 0 := by simp [unifE]
  rw [h1] at h2
  have := revE_ne h2
  have := three_le_code θ
  omega
open Classical in
noncomputable def chainR (ej : Hist Θ → Experiment Θ) : List (Experiment Θ × ℕ) → Option ℕ
  | [] => none
  | y :: rest =>
    if y = (unifE, 0) then chainR ej rest
    else if rest ≠ [] ∧ y.1 = ej rest.reverse then some y.2 else none
noncomputable def chainOut (ej : Hist Θ → Experiment Θ) (h : Hist Θ) : Option ℕ :=
  chainR ej h.reverse
theorem chainOut_snoc_unif (ej : Hist Θ → Experiment Θ) (h : Hist Θ) :
    chainOut ej (h ++ [(unifE, 0)]) = chainOut ej h := by
  unfold chainOut
  rw [List.reverse_append]
  simp [chainR]
theorem chainOut_snoc_ej (ej : Hist Θ → Experiment Θ) (h : Hist Θ) (hne : h ≠ []) (s : ℕ)
    (hs : (ej h, s) ≠ (unifE, 0)) :
    chainOut ej (h ++ [(ej h, s)]) = some s := by
  unfold chainOut
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, chainR]
  rw [if_neg hs, if_pos ⟨by simpa using hne, by simp⟩]
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
structure DData (Θ : Type u) (A : Type v) where
  σ0 : Experiment Θ
  Ntop : Option ℕ
  m : Experiment Θ × ℕ → ℕ
  vL : Experiment Θ × ℕ → ℝ
  vH : Experiment Θ × ℕ → ℝ
  cL : Experiment Θ × ℕ → Θ → ℝ
  wI : Experiment Θ × ℕ → ℝ
  th0 : Experiment Θ × ℕ → Θ
  Jf : Hist Θ → Θ → Option A → ℝ
  lx : Experiment Θ × ℕ → PMF A
variable (E : Environment Θ A) (d : DData Θ A)
noncomputable def unifP : Experiment Θ × ℕ := (unifE, 0)
noncomputable def hd (h : Hist Θ) : Experiment Θ × ℕ :=
  match h with
  | [] => unifP
  | x :: _ => x
theorem hd_cons (x : Experiment Θ × ℕ) (r : Hist Θ) : hd (x :: r) = x := rfl
open Classical in
noncomputable def nU (h : Hist Θ) : ℕ := (h.tail.filter (fun y => decide (y = unifP))).length
noncomputable def need (h : Hist Θ) : ℕ := d.m (hd h) - nU h
def Certified (h : Hist Θ) : Prop := d.m (hd h) ≤ nU h
open Classical in
noncomputable def target (h : Hist Θ) : ℝ :=
  if Certified d h then d.vH (hd h) else d.vL (hd h)
noncomputable def ejAt (h : Hist Θ) : Experiment Θ := ejE (d.Jf h) (naiveBelief E h)
noncomputable def imitVal (h : Hist Θ) : ℝ :=
  ∑ θ, naiveBelief E h θ * max (E.uState θ) (d.vL (hd h))
noncomputable def mixRU (w : ℝ) : PMF (Option (Experiment Θ)) :=
  (bern w).map fun o => if o = 1 then some revE else some unifE
def IsTop (t : ℕ) : Prop := d.Ntop = some t
open Classical in
noncomputable def nextD (t : ℕ) (h : Hist Θ) : PMF (Option (Experiment Θ)) :=
  if t + 1 ≤ h.length then PMF.pure none
  else if IsTop d t ∧ chainOut (ejAt E d) h ≠ none then PMF.pure (some unifE)
  else if Revealed h then
    (if 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧ E.uState (thG E h) < d.vH (hd h) then
      PMF.pure (some unifE) else PMF.pure none)
  else if IsTop d t then
    (if need d h = 0 then PMF.pure (some (ejAt E d h))
     else if need d h + 1 ≤ t + 1 - h.length then PMF.pure (some unifE)
     else if need d h = t + 1 - h.length ∧
        LP.lpVal E (d.vL (hd h)) (naiveBelief E h) ≤ d.vH (hd h) then PMF.pure (some unifE)
     else PMF.pure (some (ejAt E d h)))
  else
    (if need d h = 0 then PMF.pure (some revE)
     else if need d h + 1 ≤ t + 1 - h.length then PMF.pure (some unifE)
     else if need d h = t + 1 - h.length then
       (if h.length = 1 ∧ t = d.m (hd h) then mixRU (d.wI (hd h))
        else if imitVal E d h ≤ d.vH (hd h) then PMF.pure (some unifE)
        else PMF.pure (some revE))
     else PMF.pure (some revE))
open Classical in
noncomputable def certD (hs : Hist Θ) : Finset ℕ :=
  ((((hs.tail.zipIdx 1).filter (fun y => decide (y.1 = unifP))).take (d.m (hd hs))).map
    Prod.snd).toFinset
noncomputable def RtD (S : Hist Θ) : ℝ := by
  classical
  exact if S.length ≤ 1 then d.vL (hd S)
  else if 1 ≤ d.m (hd S) ∧ S.tail = List.replicate (d.m (hd S)) unifP then d.vH (hd S)
  else if Revealed S then E.uState (thG E S)
  else if d.Ntop = some (S.length - 1) then E.uBar (naiveBelief E S)
  else E.uState (thG E S)
def allD (hs : Hist Θ) : Finset ℕ := Finset.Icc 1 (hs.length - 1)
open Classical in
noncomputable def argD (hs : Hist Θ) : Finset ℕ :=
  if Certified d hs ∧ ∀ D ∈ (allD hs).powerset, RtD E d (disclosed hs D) ≤ RtD E d (disclosed hs (certD d hs))
  then certD d hs
  else if ∀ D ∈ (allD hs).powerset, RtD E d (disclosed hs D) ≤ RtD E d (disclosed hs ∅) then ∅
  else Classical.choose ((allD hs).powerset.exists_max_image
    (fun D => RtD E d (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)
open Classical in
noncomputable def revD (hs : Hist Θ) : Finset ℕ :=
  if Certified d hs ∧ 1 ≤ d.m (hd hs) then
    (if d.vH (hd hs) < E.uState (thG E hs) then allD hs else certD d hs)
  else if d.vL (hd hs) < E.uState (thG E hs) ∨
      (d.vL (hd hs) = E.uState (thG E hs) ∧ thG E hs ≠ d.th0 (hd hs)) then allD hs
  else ∅
open Classical in
noncomputable def chainD (hs : Hist Θ) : Finset ℕ :=
  if odecode (A := A) Θ ((chainOut (ejAt E d) hs).getD 0) = none then
    (if Certified d hs ∧ 1 ≤ d.m (hd hs) then certD d hs else ∅)
  else if Certified d hs ∧ 1 ≤ d.m (hd hs) ∧ E.uBar (naiveBelief E hs) < d.vH (hd hs) then certD d hs
  else allD hs
open Classical in
noncomputable def discD (t : ℕ) (hs : Hist Θ) : PMF (Finset ℕ) :=
  if hs.length ≤ 1 then PMF.pure ∅
  else if hm : ∃ x s, hs = [x, (revE, s)] ∧ ¬ IsTop d t then
    mixD (d.cL (Classical.choose hm) (decode E (Classical.choose (Classical.choose_spec hm))))
  else if IsTop d t ∧ hs.length = t + 1 ∧ chainOut (ejAt E d) hs ≠ none then PMF.pure (chainD E d hs)
  else if Revealed hs then PMF.pure (revD E d hs)
  else PMF.pure (argD E d hs)
noncomputable def sigD : SenderStrategy Θ where
  init := PMF.pure d.σ0
  next t h := nextD E d t h
  disclose t hs := discD E d t hs
theorem certD_sub (hs : Hist Θ) : certD d hs ⊆ allD hs := by
  classical
  intro i hi
  unfold certD at hi
  simp only [List.mem_toFinset, List.mem_map] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  have hy' := List.mem_of_mem_take hy
  have hy'' := (List.mem_filter.1 hy').1
  have := List.mem_zipIdx hy''
  unfold allD
  rw [Finset.mem_Icc]
  cases hs with
  | nil => simp at hy''
  | cons x r =>
    simp only [List.tail_cons, List.length_cons] at this ⊢
    omega
theorem argD_sub (hs : Hist Θ) : argD E d hs ⊆ allD hs := by
  unfold argD
  split_ifs with h1 h2
  · exact certD_sub d hs
  · exact Finset.empty_subset _
  · exact Finset.mem_powerset.1 (Classical.choose_spec ((allD hs).powerset.exists_max_image
      (fun D => RtD E d (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).1
theorem revD_sub (hs : Hist Θ) : revD E d hs ⊆ allD hs := by
  unfold revD
  split_ifs
  all_goals first | exact le_refl _ | exact certD_sub d hs | exact Finset.empty_subset _
theorem chainD_sub (hs : Hist Θ) : chainD E d hs ⊆ allD hs := by
  unfold chainD
  split_ifs
  all_goals first | exact le_refl _ | exact certD_sub d hs | exact Finset.empty_subset _
theorem sigD_wf : WellFormed (sigD E d) := by
  intro t hs D hD
  simp only [sigD, discD] at hD
  split_ifs at hD with h1 hm h3 h4
  · rw [pure_ne hD]; exact Finset.empty_subset _
  · have hx := Classical.choose_spec (Classical.choose_spec hm)
    rcases mixD_support hD with rfl | rfl
    · exact Finset.empty_subset _
    · rw [hx.1]; intro i hi; simp at hi ⊢; omega
  · rw [pure_ne hD]; exact chainD_sub E d hs
  · rw [pure_ne hD]; exact revD_sub E d hs
  · rw [pure_ne hD]; exact argD_sub E d hs
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
noncomputable def zcode (A : Type v) [Fintype A] (θ : Θ) : ℕ :=
  Fintype.card Θ + 3 + Fintype.card (Option A) + (Fintype.equivFin Θ θ : ℕ)
theorem zcode_inj : Function.Injective (zcode (Θ := Θ) A) := by
  intro a b h
  unfold zcode at h
  exact (Fintype.equivFin Θ).injective (Fin.ext (by omega))
theorem ocode_lt_zcode (o : Option A) (θ : Θ) : ocode Θ o < zcode A θ := by
  unfold ocode zcode
  have := (Fintype.equivFin (Option A) o).2
  omega
theorem code_lt_zcode (θ θ' : Θ) : code θ < zcode A θ' := by
  unfold code zcode
  have := (Fintype.equivFin Θ θ).2
  omega
noncomputable def zrevE (A : Type v) [Fintype A] : Experiment Θ := fun θ => PMF.pure (zcode A θ)
theorem zrevE_ne {θ : Θ} {s : ℕ} (h : zrevE A θ s ≠ 0) : s = zcode A θ := by
  simpa [zrevE, PMF.pure_apply] using h
open Classical in
noncomputable def zdecode (E : Environment Θ A) (s : ℕ) : Θ :=
  if h : ∃ θ, zcode A θ = s then Classical.choose h else E.prior.support_nonempty.choose
theorem zdecode_zcode (E : Environment Θ A) (θ : Θ) : zdecode E (zcode A θ) = θ := by
  unfold zdecode
  have h : ∃ θ', zcode A θ' = zcode A θ := ⟨θ, rfl⟩
  rw [dif_pos h]
  exact zcode_inj (Classical.choose_spec h)
variable (E : Environment Θ A)
include E in
theorem zrevE_ne_revE : (zrevE A : Experiment Θ) ≠ revE := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : zrevE A θ (zcode A θ) ≠ 0 := by simp [zrevE]
  rw [h1] at h2
  have := revE_ne h2
  have := code_lt_zcode (A := A) θ θ
  omega
include E in
theorem zrevE_ne_unifE : (zrevE A : Experiment Θ) ≠ unifE := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : zrevE A θ (zcode A θ) ≠ 0 := by simp [zrevE]
  rw [h1] at h2
  simp [unifE, PMF.pure_apply] at h2
  unfold zcode at h2
  omega
include E in
theorem zrevE_ne_ejE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : (zrevE A : Experiment Θ) ≠ ejE J b := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  have h2 : zrevE A θ (zcode A θ) ≠ 0 := by simp [zrevE]
  rw [h1] at h2
  unfold ejE at h2
  rw [PMF.map_apply] at h2
  obtain ⟨o, ho⟩ : ∃ o, (if zcode A θ = ocode Θ o then
      (vecPMF fun o => J θ o / b θ) o else 0) ≠ 0 := by
    by_contra hc; push Not at hc
    exact h2 (ENNReal.tsum_eq_zero.2 fun o => by convert hc o)
  split_ifs at ho with hc
  · exact absurd hc.symm (Nat.ne_of_lt (ocode_lt_zcode o θ))
  · exact ho rfl
theorem St_append_zrevE (h : Hist Θ) (s : ℕ) :
    St (h ++ [(zrevE A, s)]) ⊆ {θ | zcode A θ = s}.toFinset := by
  intro θ hθ
  rw [mem_St] at hθ
  have := hθ (zrevE A, s) (by simp)
  simp only [Set.mem_toFinset, Set.mem_setOf_eq]
  exact (zrevE_ne this).symm
open Classical in
noncomputable def flD (A : Type v) [Fintype A] (t : ℕ) (s : Sig Θ) : ℕ :=
  if Bnd.exh t s = 1 ∧ firstExp t s ≠ some revE ∧ firstExp t s ≠ some (zrevE A) then 1 else 0
def tot (s : Sig Θ) : ℕ := nDisc s + nStop s
abbrev RKD := Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Lex (ℕ × Ordinal.{u})))))
noncomputable def rkZ (s : ℕ) : ℕ := uRank E (zdecode E s)
def desHeadD (A : Type v) [Fintype A] (s : Sig Θ) : Prop :=
  (∃ o, s = [(1, SAct.exp (zrevE A) o)]) ∨
    (∃ σ0 o0 o, s = [(0, SAct.exp σ0 o0), (1, SAct.exp (zrevE A) o)])
open Classical in
noncomputable def wcodeD (A : Type v) [Fintype A] (s : Sig Θ) : Ordinal.{u} :=
  if desHeadD A s then Ordinal.typein (@WellOrderingRel (Sig Θ)) s
  else Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s
theorem wcodeD_inj : Function.Injective (wcodeD (Θ := Θ) A) := by
  intro a b h
  unfold wcodeD at h
  have hlt : ∀ s s' : Sig Θ, Ordinal.typein (@WellOrderingRel (Sig Θ)) s ≠
      Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' := by
    intro s s' he
    have h1 := Ordinal.typein_lt_type (@WellOrderingRel (Sig Θ)) s
    have h2 : Ordinal.type (@WellOrderingRel (Sig Θ)) ≤
        Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s' :=
      le_self_add
    rw [← he] at h2
    exact absurd h1 (not_lt.2 h2)
  split_ifs at h with ha hb hb
  · exact typein_inj' h
  · exact absurd h (hlt a b)
  · exact absurd h.symm (hlt b a)
  · exact typein_inj' (add_left_cancel h)
noncomputable def keyD (t : ℕ) (s : Sig Θ) : RKD :=
  toLex (flD A t s, toLex (tot s, toLex (dd (zrevE A) s, toLex (cth (zrevE A) (rkZ E) s,
    toLex (s.length, wcodeD A s)))))
theorem tot_append (s l : Sig Θ) : tot (s ++ l) = tot s + tot l := by
  unfold tot; rw [Bnd.nDisc_append, Bnd.nStop_append]; ring
theorem flD_mono (t : ℕ) (s l : Sig Θ) : flD A t s ≤ flD A t (s ++ l) := by
  rcases Nat.eq_zero_or_pos (Bnd.exh t s) with h0 | h0
  · have : flD A t s = 0 := by unfold flD; rw [if_neg]; rw [h0]; simp
    rw [this]; exact Nat.zero_le _
  · have h1 : Bnd.exh t s = 1 := le_antisymm (exh_le_one _ _) h0
    have h' : Bnd.exh t (s ++ l) = 1 := le_antisymm (exh_le_one _ _) (h1 ▸ exh_mono t s l)
    have hne : firstExp t s ≠ none := by
      unfold Bnd.exh at h1
      split_ifs at h1 with hc
      · obtain ⟨_, σ, o, hm⟩ := hc; exact firstExp_of_mem t s σ o hm
    have := firstExp_append t s l hne
    unfold flD
    rw [h1, h', this]
theorem keyD_mono (t : ℕ) (s l : Sig Θ) (hl : l ≠ []) :
    keyD E t s < keyD E t (s ++ l) := by
  unfold keyD
  rcases (flD_mono (A := A) t s l).lt_or_eq with hf | hf
  · rw [Prod.Lex.toLex_lt_toLex]; left; exact hf
  rw [← hf, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
  rw [tot_append]
  rcases Nat.eq_zero_or_pos (tot l) with ht | ht
  · rw [ht, add_zero, Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
    have hd : nDisc l = 0 := by unfold tot at ht; omega
    have hdt := desTail_append_none (zrevE A) s l hl hd
    have hdd : dd (zrevE A) (s ++ l) = 1 := by unfold dd; rw [if_pos hdt]
    by_cases hs : desTail (zrevE A) s = none
    · have hdd' : dd (zrevE A) s = 1 := by unfold dd; rw [if_pos hs]
      have hc : cth (zrevE A) (rkZ E) s = 0 := by unfold cth; rw [hs]
      have hc' : cth (zrevE A) (rkZ E) (s ++ l) = 0 := by unfold cth; rw [hdt]
      rw [hdd, hdd', hc, hc', Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]; right; refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]; left
      simp only [List.length_append]; have := List.length_pos_iff.2 hl; omega
    · have hdd' : dd (zrevE A) s = 0 := by unfold dd; rw [if_neg hs]
      rw [hdd, hdd', Prod.Lex.toLex_lt_toLex]; left; omega
  · rw [Prod.Lex.toLex_lt_toLex]; left; omega
theorem keyD_inj (t t' : ℕ) (s s' : Sig Θ) (h : keyD E t s = keyD E t' s') : s = s' := by
  have h2 := congrArg (fun x => (ofLex (ofLex (ofLex (ofLex (ofLex x).2).2).2).2).2) h
  simp only [keyD, ofLex_toLex] at h2
  exact wcodeD_inj h2
theorem keyD_share (t t' : ℕ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) :
    keyD E t s = keyD E t' s := by
  have hexh : ∀ t, Bnd.exh t s = 0 := by
    intro t
    unfold Bnd.exh
    rw [if_neg]
    rintro ⟨ht, σ, o, hσ⟩
    have := hs _ hσ
    simp at this; omega
  have hfl : ∀ t, flD A t s = 0 := by
    intro t; unfold flD; rw [if_neg]; rw [hexh t]; simp
  simp only [keyD, hfl]
noncomputable def rankD : GenRank Θ RKD.{u} where
  κ' := keyD (A := A) E
  inj t t' s s' h := keyD_inj E t t' s s' h
  mono t s l hl := keyD_mono E t s l hl
  share t t' s hs := keyD_share E t t' s hs
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
noncomputable def ejAt (h : Hist Θ) : Experiment Θ := ejE (Jf h) (naiveBelief E h)
noncomputable def RtB (h : Hist Θ) : ℝ :=
  if h.length = 1 then vOf v0 h
  else if h.length = N + 1 then E.uBar (naiveBelief E h)
  else E.uState (thG E h)
open Classical in
noncomputable def argB (hs : Hist Θ) : Finset ℕ :=
  if ∀ D ∈ (Finset.Icc 1 (hs.length - 1)).powerset, RtB E N v0 (disclosed hs D) ≤ vOf v0 hs then ∅
  else Classical.choose ((Finset.Icc 1 (hs.length - 1)).powerset.exists_max_image
    (fun D => RtB E N v0 (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace InfraR
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (G : SenderStrategy Θ) (R : GenRank Θ K) (σE : Experiment Θ)
variable {E G R σE}
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace InfraR
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem stratStep_le_one' (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stratStep G t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stratStep]
  | cons y ys ih =>
    intro pre
    simp only [stratStep]
    exact mul_le_one' (PMF.coe_le_one _ _) (ih _)
theorem stratF_le_one' (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    stratF G t hs D ≤ 1 := by
  unfold stratF
  refine mul_le_one' (mul_le_one' ?_ ?_) (PMF.coe_le_one _ _)
  · cases hs with
    | nil => simp [stratPath]
    | cons x r => exact mul_le_one' (PMF.coe_le_one _ _) (stratStep_le_one' G t r _)
  · split_ifs
    · exact PMF.coe_le_one _ _
    · exact le_rfl
theorem Fd_le_one' (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Fd G t hs D ≤ 1 :=
  stratF_le_one' _ _ _ _
theorem Fd_ne_zero' (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (P : Play Θ)
    (hP : Feasible p P) : Fd G P.t P.hs P.D ≠ 0 := by
  have h := playLaw_forced_ne_zero E p G P hP
  rw [playLaw_factor E p _ P hP] at h
  intro h0
  apply h
  rw [show stratF (forced G (devs G P)) P.t P.hs P.D = Fd G P.t P.hs P.D from rfl, h0, mul_zero]
theorem LexData.recvBelief_single {p : PMF ℕ} (L : LexData Θ K p) (h : Hist Θ) (k : K)
    (hk : ∃ P ∈ recvInfo p h, L.κ P = k) (hmin : ∀ P ∈ recvInfo p h, k ≤ L.κ P) (θs : Θ)
    (hθ : ∀ P ∈ recvInfo p h, L.κ P = k → P.θ = θs) (θ : Θ) :
    recvBelief L.nu p h θ = if θ = θs then 1 else 0 := by
  have hsub : recvInfo p h ∩ feasibleSet p = recvInfo p h :=
    Set.inter_eq_left.2 fun P hP => hP.1
  obtain ⟨P0, hP0, hP0k⟩ := hk
  have hB : (recvInfo p h ∩ feasibleSet p).Nonempty := ⟨P0, hP0, hP0.1⟩
  have hkey : L.key _ hB = k := L.key_eq _ hB k ⟨P0, ⟨hP0, hP0.1⟩, hP0k⟩ (fun P hP => hmin P hP.1)
  unfold recvBelief
  rw [L.nu_eq _ _ hB, hkey]
  split_ifs with he
  · subst he
    have hset : recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k = recvInfo p h ∩ L.cls k := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hθ P h1 h3.2⟩, h3⟩
    rw [hset, ENNReal.div_self]
    · simp
    · have := L.S_cls_pos _ hB; rwa [hkey] at this
    · exact L.S_cls_ne_top _ k
  · have hset : recvInfo p h ∩ {P | P.θ = θ} ∩ L.cls k = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact he (h2 ▸ hθ P h1 h3.2)
    rw [hset, L.S_empty_of rfl, ENNReal.zero_div, ENNReal.toReal_zero]
theorem recvBelief_coords (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) (h : Hist Θ) (t0 : ℕ) (H : Hist Θ) (D0 : Finset ℕ)
    (hk : ∃ P ∈ recvInfo p h, P.t = t0 ∧ P.hs = H ∧ P.D = D0)
    (hmin : ∀ P ∈ recvInfo p h, R.κ' t0 (devsQ G t0 H D0) ≤ R.κ' P.t (devs G P))
    (hco : ∀ P ∈ recvInfo p h, R.κ' P.t (devs G P) = R.κ' t0 (devsQ G t0 H D0) →
      P.t = t0 ∧ P.hs = H ∧ P.D = D0)
    (θ : Θ) : recvBelief (genLex E p G R).nu p h θ = naiveBelief E H θ := by
  obtain ⟨P0, hP0, ht0, hH0, hD0⟩ := hk
  have hpt : p t0 ≠ 0 := ht0 ▸ hP0.1.1
  have hFd : Fd G t0 H D0 ≠ 0 := by
    have := Fd_ne_zero' E p G P0 hP0.1
    rwa [ht0, hH0, hD0] at this
  refine (genLex E p G R).recvBelief_naive E h (R.κ' t0 (devsQ G t0 H D0)) ⟨P0, hP0, ?_⟩
    (fun P hP => hmin P hP) H (p t0 * Fd G t0 H D0) (mul_ne_zero hpt hFd)
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Fd_le_one' G t0 H D0))) ?_ θ
  · show R.κ' P0.t (devs G P0) = _
    rw [devs_eq, ht0, hH0, hD0]
  · intro θ
    rw [genLex_S_theta E p _ R (recvInfo p h)
      {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = h} θ _ ?hX]
    case hX =>
      intro q hpos
      constructor
      · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
      · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
    congr 1
    rw [tsum_eq_single (t0, H, D0)]
    · rw [Set.indicator_of_mem]
      · show p t0 * lik θ H * Fd G t0 H D0 = lik θ H * (p t0 * Fd G t0 H D0)
        ring
      · refine ⟨⟨⟨hpt, ?_, ?_, ?_⟩, ?_⟩, ⟨hpt, ?_, ?_, ?_⟩, rfl⟩
        all_goals first
          | (rw [← hH0]; exact hP0.1.2.1)
          | (rw [← hH0, ← ht0]; exact hP0.1.2.2.1)
          | (rw [← hH0, ← hD0]; exact hP0.1.2.2.2.2)
          | (simp only; rw [← hH0, ← hD0]; exact hP0.2)
    · intro q hq
      by_cases hpos : ∀ x ∈ q.2.1, x.1 θ x.2 ≠ 0
      · apply Set.indicator_of_notMem
        rintro ⟨⟨hF, hd⟩, -, hkq⟩
        apply hq
        have := hco ⟨θ, q.1, q.2.1, q.2.2⟩ ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩ hkq
        obtain ⟨q1, q2, q3⟩ := q
        simp only at this
        rw [this.1, this.2.1, this.2.2]
      · by_cases hm : q ∈ {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
            Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = h} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
            R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' t0 (devsQ G t0 H D0)}
        · rw [Set.indicator_of_mem hm, lik_eq_zero hpos]; simp
        · exact Set.indicator_of_notMem hm _
end InfraR
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace InfraR
open Play Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
theorem disclosed_length_le (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (by simp)
theorem disclosed_full {hs : Hist Θ} {D : Finset ℕ}
    (hl : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at hl ⊢
    have hl' : (List.filter (fun y => decide (y.2 ∈ D)) (r.zipIdx 1)).length =
        (r.zipIdx 1).length := by rw [hl, List.length_zipIdx]
    have hall := List.length_filter_eq_length_iff.1 hl'
    refine ⟨?_, ?_⟩
    · congr 1
      rw [List.filter_eq_self.2 hall]
      exact List.zipIdx_map_fst 1 r
    · intro i hi
      simp only [Finset.mem_Icc, Nat.add_sub_cancel] at hi
      have hmem : (r[i - 1]'(by omega), i) ∈ r.zipIdx 1 := by
        rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        refine ⟨hi.1, ?_⟩
        simp only [List.getElem?_eq_getElem (show i - 1 < r.length by omega)]
      have := hall _ hmem
      simpa using this
theorem full_coords {p : PMF ℕ} {N : ℕ} (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ}
    (hl : h.length = N + 1) {P : Play Θ} (hP : P ∈ recvInfo p h) :
    P.t = N ∧ P.hs = h ∧ P.D = Finset.Icc 1 N := by
  obtain ⟨hF, hd⟩ := hP
  have h1 := disclosed_length_le P.hs P.D
  rw [hd, hl] at h1
  have h2 := hF.2.2.1
  have htN : P.t ≤ N := by
    by_contra hc
    exact hF.1 (hmax _ (by omega))
  have hlen : P.hs.length = N + 1 := by omega
  have hfull := disclosed_full (hs := P.hs) (D := P.D) (by rw [hd, hl, hlen])
  refine ⟨by omega, hfull.1.symm.trans hd, ?_⟩
  apply Finset.Subset.antisymm
  · have := hF.2.2.2.2; rwa [hlen, Nat.add_sub_cancel] at this
  · intro i hi; exact hfull.2 i (by rwa [hlen, Nat.add_sub_cancel])
theorem recvBelief_full (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) {N : ℕ} (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ}
    (hl : h.length = N + 1) (hne : (recvInfo p h).Nonempty) (θ : Θ) :
    recvBelief (genLex E p G R).nu p h θ = naiveBelief E h θ := by
  obtain ⟨P0, hP0⟩ := hne
  refine recvBelief_coords E p G R h N h (Finset.Icc 1 N) ⟨P0, hP0, full_coords hmax hl hP0⟩
    (fun P hP => ?_) (fun P hP _ => full_coords hmax hl hP) θ
  obtain ⟨h1, h2, h3⟩ := full_coords hmax hl hP
  rw [devs_eq, h1, h2, h3]
end InfraR
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (d : DData Θ A)
noncomputable abbrev GD : SenderStrategy Θ := sigD E d
noncomputable abbrev νD : ConditionalLaw (Play Θ) := (genLex E p (GD E d) (rankD E)).nu
noncomputable def αD : ReceiverStrategy Θ A := fun h =>
  if h.length = 1 then d.lx (hd h) else PMF.pure (bestU E (recvBelief (νD E p d) p h))
theorem νD_cps : IsCPS p (νD E p d) := (genLex E p (GD E d) (rankD E)).isCPS
theorem νD_induced : IsInduced E p (GD E d) (νD E p d) :=
  genLex_isInduced E p (GD E d) (rankD E) (sigD_wf E d)
theorem αD_opt (hlx : ∀ x, (recvInfo p [x]).Nonempty → ∀ a, d.lx x a ≠ 0 →
      a ∈ E.Astar (recvBelief (νD E p d) p [x]))
    (h : Hist Θ) (hne : (recvInfo p h).Nonempty) (a : A) (ha : αD E p d h a ≠ 0) :
    a ∈ E.Astar (recvBelief (νD E p d) p h) := by
  unfold αD at ha
  split_ifs at ha with hl
  · obtain ⟨x, rfl⟩ : ∃ x, h = [x] := by
      match h, hl with
      | [x], _ => exact ⟨x, rfl⟩
    exact hlx x hne a ha
  · rw [pure_ne ha]
    exact bestU_mem E _
theorem recvValue_αD {h : Hist Θ} (hl : h.length ≠ 1) :
    recvValue E (αD E p d) h = E.uBar (recvBelief (νD E p d) p h) := by
  rw [recvValue_pure E _ h (bestU E (recvBelief (νD E p d) p h)) (by unfold αD; rw [if_neg hl]),
    us_bestU]
theorem suppIn_recvD {h : Hist Θ} (hne : (recvInfo p h).Nonempty) :
    SuppIn (St h) (recvBelief (νD E p d) p h) := by
  obtain ⟨h1, h2⟩ := Infra.recvBelief_simplex_support p _ (νD_cps E p d) h hne
  exact ⟨h1, fun θ hθ => mem_St.2 (h2 θ hθ)⟩
theorem recvBelief_revealed {h : Hist Θ} (hne : (recvInfo p h).Nonempty) {θ : Θ}
    (hθ : St h = {θ}) : recvBelief (νD E p d) p h = Pi.single θ 1 := by
  have := suppIn_recvD E p d hne
  rw [hθ] at this
  exact simplex_single this
theorem recvValue_full {N : ℕ} (hmax : ∀ t, N < t → p t = 0) {h : Hist Θ}
    (hl : h.length = N + 1) (hl1 : h.length ≠ 1) (hne : (recvInfo p h).Nonempty) :
    recvValue E (αD E p d) h = E.uBar (naiveBelief E h) := by
  rw [recvValue_αD E p d hl1]
  congr 1
  funext θ
  exact recvBelief_full E p (GD E d) (rankD E) hmax hl hne θ
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR
variable {Θ : Type u} [Fintype Θ] [DecidableEq Θ]
theorem expDevs_exp' (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys, ∃ σ o, e.2 = SAct.exp σ o ∧ (σ, o) ∈ ys := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, _, rfl, by simp⟩
      · simp at he
    · obtain ⟨σ, o, h1, h2⟩ := ih _ e he
      exact ⟨σ, o, h1, List.mem_cons_of_mem _ h2⟩
theorem prefDevs_exp' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, ∃ σ o, e.2 = SAct.exp σ o ∧ (σ, o) ∈ h := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨_, _, rfl, by simp⟩
      · simp at he
    · obtain ⟨σ, o, h1, h2⟩ := expDevs_exp' G t r [x0] e he
      exact ⟨σ, o, h1, List.mem_cons_of_mem _ h2⟩
theorem nDisc_prefDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nDisc (prefDevs G t h) = 0 := by
  unfold nDisc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, o, hσ, -⟩ := prefDevs_exp' G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isDisc]
theorem nStop_prefDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) : nStop (prefDevs G t h) = 0 := by
  unfold nStop
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨σ, o, hσ, -⟩ := prefDevs_exp' G t h e he
  obtain ⟨i, a⟩ := e
  simp only at hσ; subst hσ; simp [isStop]
theorem nStop_discDevs' (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (D : Finset ℕ) :
    nStop (discDevs G t h D) = 0 := by
  unfold discDevs; split_ifs <;> simp [nStop, isStop]
theorem disclose_ne_of_nDisc {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ}
    (h : nDisc (devsQ G t hs D) = 0) : G.disclose t hs D ≠ 0 := by
  intro h0
  unfold devsQ discDevs at h
  rw [if_pos h0, nDisc_append] at h
  simp [nDisc, isDisc] at h
theorem nStop_devsQ (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    nStop (devsQ G t hs D) = nStop (stopDevs G t hs) := by
  unfold devsQ
  rw [nStop_append, nStop_append, nStop_prefDevs', nStop_discDevs']; simp
theorem stopDevs_nil_of_nStop {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ}
    (h : nStop (stopDevs G t hs) = 0) : ¬ (hs.length ≤ t ∧ G.next t hs none = 0) := by
  intro hc
  unfold stopDevs at h
  rw [if_pos hc] at h
  simp [nStop, isStop] at h
theorem exp_mem_devsQ {G : SenderStrategy Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} {k : ℕ}
    {σ : Experiment Θ} {o : ℕ} (h : (k, SAct.exp σ o) ∈ devsQ G t hs D) : (σ, o) ∈ hs := by
  unfold devsQ at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨σ', o', h1, h2⟩ := prefDevs_exp' G t hs _ h
    simp only [SAct.exp.injEq] at h1
    rw [h1.1, h1.2]; exact h2
  · unfold stopDevs at h; split_ifs at h <;> simp at h
  · unfold discDevs at h; split_ifs at h <;> simp at h
theorem firstExp_none (t : ℕ) : ∀ (l : Sig Θ), (∀ e ∈ l, e.1 < t) → firstExp t l = none := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro hl
    obtain ⟨k, act⟩ := a
    have hk : k < t := hl (k, act) (by simp)
    have hr := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    cases act with
    | exp σ o => simp only [firstExp]; rw [if_neg (by omega)]; exact hr
    | stop => simp only [firstExp]; exact hr
    | disc D => simp only [firstExp]; exact hr
theorem firstExp_append_none (t : ℕ) : ∀ (l m : Sig Θ), firstExp t l = none →
    firstExp t (l ++ m) = firstExp t m := by
  intro l
  induction l with
  | nil => intro m _; rfl
  | cons a r ih =>
    intro m hl
    obtain ⟨k, act⟩ := a
    cases act with
    | exp σ o =>
      simp only [List.cons_append, firstExp] at hl ⊢
      split_ifs at hl ⊢ with hk
      · exact ih m hl
    | stop => simp only [List.cons_append, firstExp] at hl ⊢; exact ih m hl
    | disc D => simp only [List.cons_append, firstExp] at hl ⊢; exact ih m hl
theorem firstExp_cons_self (t : ℕ) (σ : Experiment Θ) (o : ℕ) (m : Sig Θ) :
    firstExp t ((t, SAct.exp σ o) :: m) = some σ := by
  simp [firstExp]
variable (rev : Experiment Θ) (rk : ℕ → ℕ) (N : ℕ)
theorem dd_of_nDisc {s : Sig Θ} (h : nDisc s = 0) : dd rev s = 1 := by
  unfold dd
  rw [if_pos]
  unfold desTail
  match hr : s.reverse with
  | [] => rfl
  | (k, SAct.disc D) :: _ =>
    exfalso
    have hm : (k, SAct.disc D) ∈ s := by rw [← List.mem_reverse, hr]; simp
    have : 0 < nDisc s := List.length_pos_of_mem (List.mem_filter.2 ⟨hm, by simp [isDisc]⟩)
    omega
  | (_, SAct.exp _ _) :: _ => rfl
  | (_, SAct.stop) :: _ => rfl
theorem cth_of_dd {s : Sig Θ} (h : dd rev s = 1) : cth rev rk s = 0 := by
  unfold dd at h; unfold cth
  split_ifs at h with h1
  rw [h1]
theorem desTail_some {s : Sig Θ} {o : ℕ} (h : desTail rev s = some o) :
    ∃ k, (k, SAct.exp rev o) ∈ s := by
  unfold desTail at h
  match hr : s.reverse with
  | (_, SAct.disc _) :: (k, SAct.exp σ o') :: _ =>
    rw [hr] at h
    simp only at h
    split_ifs at h with hσ
    · simp only [Option.some.injEq] at h
      subst hσ h
      exact ⟨k, by rw [← List.mem_reverse, hr]; simp⟩
  | [] => rw [hr] at h; simp at h
  | [_] => rw [hr] at h; cases ‹ℕ × SAct Θ› with | mk a b => cases b <;> simp at h
  | (_, SAct.disc _) :: (_, SAct.stop) :: _ => rw [hr] at h; simp at h
  | (_, SAct.disc _) :: (_, SAct.disc _) :: _ => rw [hr] at h; simp at h
  | (_, SAct.exp _ _) :: _ :: _ => rw [hr] at h; simp at h
  | (_, SAct.stop) :: _ :: _ => rw [hr] at h; simp at h
theorem cth_of_desTail {s : Sig Θ} {o : ℕ} (h : desTail rev s = some o) : cth rev rk s = rk o := by
  unfold cth; rw [h]
theorem dd_zero {s : Sig Θ} (h : dd rev s = 0) : ∃ o, desTail rev s = some o := by
  unfold dd at h
  split_ifs at h with h1
  exact Option.ne_none_iff_exists'.1 h1
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
include E in
theorem ejE_ne_unifE (J : Θ → Option A → ℝ) (b : Θ → ℝ) : ejE J b ≠ (unifE : Experiment Θ) := by
  intro h
  obtain ⟨θ⟩ : Nonempty Θ := ⟨E.prior.support_nonempty.choose⟩
  have h1 := congrFun h θ
  obtain ⟨o, ho⟩ := (ejE J b θ).support_nonempty
  have h2 : (unifE : Experiment Θ) θ o ≠ 0 := by rw [← h1]; exact (PMF.mem_support_iff _ _).1 ho
  have h3 : o = 0 := by
    by_contra hc; apply h2; simp [unifE, PMF.pure_apply, hc]
  subst h3
  have h4 : (ejE J b θ) 0 ≠ 0 := (PMF.mem_support_iff _ _).1 ho
  unfold ejE at h4
  rw [← PMF.mem_support_iff, PMF.support_map] at h4
  obtain ⟨a, -, ha⟩ := h4
  have := code_lt_ocode (A := A) θ a
  have := three_le_code θ
  omega
theorem chainOut_snoc_revE (h : Hist Θ) (s : ℕ) :
    chainOut (ejAt E Jf) (h ++ [(revE, s)]) = none := by
  unfold chainOut
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, chainR]
  rw [if_neg (fun he => unifE_ne_revE E (congrArg Prod.fst he).symm),
    if_neg (fun he => ejE_ne_revE E _ _ he.2.symm)]
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem disclosed_all_eq (hs : Hist Θ) : disclosed hs (Finset.Icc 1 (hs.length - 1)) = hs :=
  disclosed_all' hs _ subset_rfl
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem unifE_ne {θ : Θ} {s : ℕ} (h : (unifE : Experiment Θ) θ s ≠ 0) : s = 0 := by
  simpa [unifE, PMF.pure_apply] using h
theorem St_snoc_unif (h : Hist Θ) : St (h ++ [unifP]) = St h := by
  ext θ
  simp only [mem_St, List.mem_append, List.mem_singleton]
  constructor
  · intro H x hx; exact H x (Or.inl hx)
  · rintro H x (hx | rfl)
    · exact H x hx
    · simp [unifP, unifE, PMF.pure_apply]
theorem naiveBelief_snoc_unif (E : Environment Θ A) (h : Hist Θ) :
    naiveBelief E (h ++ [unifP]) = naiveBelief E h := by
  have : ∀ θ, naiveLik E (h ++ [unifP]) θ = naiveLik E h θ := fun θ => by
    unfold naiveLik; simp [List.map_append, List.prod_append, unifP, unifE, PMF.pure_apply]
  funext θ; unfold naiveBelief; simp only [this]
theorem hd_append {h : Hist Θ} (hne : h ≠ []) (l : Hist Θ) : hd (h ++ l) = hd h := by
  cases h with
  | nil => exact absurd rfl hne
  | cons x r => rfl
open Classical in
theorem nU_snoc {h : Hist Θ} (hne : h ≠ []) (y : Experiment Θ × ℕ) :
    nU (h ++ [y]) = nU h + (if y = unifP then 1 else 0) := by
  classical
  cases h with
  | nil => exact absurd rfl hne
  | cons x r =>
    unfold nU
    simp only [List.cons_append, List.tail_cons, List.filter_append, List.length_append]
    congr 1
    by_cases hy : y = unifP
    · simp [hy]
    · simp [hy]
open Classical in
theorem nU_snoc_unif {h : Hist Θ} (hne : h ≠ []) : nU (h ++ [unifP]) = nU h + 1 := by
  rw [nU_snoc hne]; simp
theorem Revealed_of_snoc {h : Hist Θ} {y : Experiment Θ × ℕ} (hS : (St (h ++ [y])).Nonempty)
    (hr : Revealed h) : Revealed (h ++ [y]) := by
  obtain ⟨θ, hθ⟩ := hr
  refine ⟨θ, ?_⟩
  have hsub : St (h ++ [y]) ⊆ St h := St_mono fun z hz => List.mem_append_left _ hz
  apply Finset.Subset.antisymm
  · exact hsub.trans hθ.le
  · obtain ⟨θ', hθ'⟩ := hS
    have := hsub hθ'
    rw [hθ, Finset.mem_singleton] at this
    subst this
    exact Finset.singleton_subset_iff.2 hθ'
theorem revealed_of_zrevE (E : Environment Θ A) {h : Hist Θ} {s : ℕ}
    (hS : (St (h ++ [(zrevE A, s)])).Nonempty) : Revealed (h ++ [(zrevE A, s)]) := by
  obtain ⟨θ, hθ⟩ := hS
  refine ⟨θ, Finset.Subset.antisymm (fun θ' hθ' => ?_) (Finset.singleton_subset_iff.2 hθ)⟩
  have h1 := St_append_zrevE (A := A) h s hθ
  have h2 := St_append_zrevE (A := A) h s hθ'
  simp only [Set.mem_toFinset, Set.mem_setOf_eq] at h1 h2
  rw [Finset.mem_singleton]
  exact zcode_inj (h2.trans h1.symm)
theorem not_revealed_of_two {h : Hist Θ} {θ θ' : Θ} (h1 : θ ∈ St h) (h2 : θ' ∈ St h) (hne : θ ≠ θ') :
    ¬ Revealed h := by
  rintro ⟨θs, hs⟩
  rw [hs, Finset.mem_singleton] at h1 h2
  exact hne (h1.trans h2.symm)
theorem two_of_not_revealed {h : Hist Θ} (hS : (St h).Nonempty) (hnr : ¬ Revealed h) {θ : Θ}
    (hθ : θ ∈ St h) : ∃ θ' ∈ St h, θ' ≠ θ := by
  by_contra hc
  push Not at hc
  exact hnr ⟨θ, Finset.eq_singleton_iff_unique_mem.2 ⟨hθ, fun θ' h' => hc θ' h'⟩⟩
theorem not_revealed_mono {h h' : Hist Θ} (hsub : St h ⊆ St h') (hS : (St h).Nonempty)
    (hnr : ¬ Revealed h) : ¬ Revealed h' := by
  obtain ⟨θ, hθ⟩ := hS
  obtain ⟨θ', h', hne⟩ := two_of_not_revealed ⟨θ, hθ⟩ hnr hθ
  exact not_revealed_of_two (hsub hθ) (hsub h') (Ne.symm hne)
theorem disclosed_full {hs : Hist Θ} {D : Finset ℕ} (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs := by
  cases hs with
  | nil => rfl
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h ⊢
    have h1 : ((r.zipIdx 1).filter (fun y => y.2 ∈ D)) = r.zipIdx 1 := by
      apply List.filter_eq_self.2
      have := List.length_filter_eq_length_iff.1 (h.trans (List.length_zipIdx).symm)
      exact this
    rw [h1]
    congr 1
    exact List.zipIdx_map_fst 1 r
theorem filter_sublist_snd {α : Type*} :
    ∀ (L T : List (α × ℕ)), T.Sublist L → (L.map Prod.snd).Nodup →
      L.filter (fun y => decide (y.2 ∈ (T.map Prod.snd).toFinset)) = T := by
  intro L
  induction L with
  | nil => intro T hT _; rw [List.sublist_nil.1 hT]; rfl
  | cons a L ih =>
    intro T hT hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hT with
    | cons _ hT' =>
      rw [List.filter_cons, if_neg]
      · exact ih T hT' hnd.2
      · simp only [List.mem_toFinset, List.mem_map, decide_eq_true_eq, not_exists, not_and]
        intro b hb hba
        apply hnd.1
        rw [← hba]
        exact List.mem_map_of_mem (hT'.subset hb)
    | cons_cons _ hT' =>
      rename_i T'
      rw [List.filter_cons, if_pos (by simp)]
      congr 1
      have hcg : L.filter (fun y => decide (y.2 ∈ ((a :: T').map Prod.snd).toFinset)) =
          L.filter (fun y => decide (y.2 ∈ (T'.map Prod.snd).toFinset)) := by
        apply List.filter_congr
        intro y hy
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
          decide_eq_decide]
        constructor
        · rintro (h | h)
          · exact absurd (h ▸ List.mem_map_of_mem hy) hnd.1
          · exact h
        · exact Or.inr
      rw [hcg]
      exact ih T' hT' hnd.2
variable (d : DData Θ A)
theorem disclosed_certD {hs : Hist Θ} (hne : hs ≠ []) (hc : Certified d hs) :
    disclosed hs (certD d hs) = hd hs :: List.replicate (d.m (hd hs)) unifP := by
  classical
  cases hs with
  | nil => exact absurd rfl hne
  | cons x r =>
    simp only [disclosed, hd_cons]
    congr 1
    set L := r.zipIdx 1 with hL
    set U := L.filter (fun y => decide (y.1 = unifP)) with hU
    have hnd : (L.map Prod.snd).Nodup := by
      rw [hL]
      have : (r.zipIdx 1).map Prod.snd = List.range' 1 r.length := by
        rw [List.zipIdx_map_snd]
      rw [this]; exact List.nodup_range'
    have hsub : (U.take (d.m x)).Sublist L := (List.take_sublist _ _).trans (List.filter_sublist)
    have hcert : certD d (x :: r) = ((U.take (d.m x)).map Prod.snd).toFinset := rfl
    rw [hcert, filter_sublist_snd L _ hsub hnd]
    have hlenU : d.m x ≤ U.length := by
      have : nU (x :: r) = U.length := by
        unfold nU
        simp only [List.tail_cons, hU, hL]
        conv_lhs => rw [← List.zipIdx_map_fst 1 r]
        rw [List.filter_map, List.length_map]
        rfl
      unfold Certified at hc
      rw [this] at hc; exact hc
    apply List.eq_replicate_iff.2
    refine ⟨by simp; omega, fun b hb => ?_⟩
    rw [List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    have := (List.mem_filter.1 (List.mem_of_mem_take hy)).2
    simpa using this
theorem disclosed_allD (hs : Hist Θ) : disclosed hs (allD hs) = hs := disclosed_all_eq hs
variable (E : Environment Θ A)
theorem mixRU_support {w : ℝ} {o : Option (Experiment Θ)} (h : mixRU w o ≠ 0) :
    o = some revE ∨ o = some unifE := by
  classical
  unfold mixRU at h
  rw [← PMF.mem_support_iff, PMF.support_map] at h
  obtain ⟨b, -, rfl⟩ := h
  by_cases hb : b = 1
  · left; simp [hb]
  · right; simp [hb]
theorem mixRU_none {w : ℝ} : mixRU (Θ := Θ) w none = 0 := by
  by_contra h
  rcases mixRU_support h with h | h <;> simp at h
theorem nextD_none {t : ℕ} {h : Hist Θ} (hn : nextD E d t h none ≠ 0) :
    t + 1 ≤ h.length ∨ Revealed h := by
  by_contra hc
  push Not at hc
  apply hn
  unfold nextD
  rw [if_neg (by omega)]
  split_ifs <;> simp_all [PMF.pure_apply, mixRU_none]
theorem nextD_last {t : ℕ} {pre : Hist Θ} (hpl : pre.length = t) (hnr : ¬ Revealed pre)
    {e : Experiment Θ} (he : nextD E d t pre (some e) ≠ 0) :
    (IsTop d t ∧ chainOut (ejAt E d) pre ≠ none ∧ e = unifE) ∨ e = revE ∨
      (IsTop d t ∧ e = ejAt E d pre) ∨
      (e = unifE ∧ need d pre = 1 ∧
        ((IsTop d t ∧ LP.lpVal E (d.vL (hd pre)) (naiveBelief E pre) ≤ d.vH (hd pre)) ∨
         (¬ IsTop d t ∧ ((pre.length = 1 ∧ t = d.m (hd pre)) ∨ imitVal E d pre ≤ d.vH (hd pre))))) := by
  have hk : t + 1 - pre.length = 1 := by omega
  unfold nextD at he
  rw [if_neg (by omega)] at he
  by_cases hc : IsTop d t ∧ chainOut (ejAt E d) pre ≠ none
  · rw [if_pos hc] at he
    left; exact ⟨hc.1, hc.2, Option.some.inj (pure_ne he)⟩
  rw [if_neg hc, if_neg hnr] at he
  rw [hk] at he
  by_cases ht : IsTop d t
  · rw [if_pos ht] at he
    split_ifs at he with h1 h2 h3
    · right; right; left; exact ⟨ht, Option.some.inj (pure_ne he)⟩
    · omega
    · right; right; right
      refine ⟨Option.some.inj (pure_ne he), h3.1, Or.inl ⟨ht, h3.2⟩⟩
    · right; right; left; exact ⟨ht, Option.some.inj (pure_ne he)⟩
  · rw [if_neg ht] at he
    split_ifs at he with h1 h2 h3 h4 h5
    · right; left; exact Option.some.inj (pure_ne he)
    · omega
    · rcases mixRU_support he with h | h
      · right; left; exact Option.some.inj h
      · right; right; right
        exact ⟨Option.some.inj h, h3, Or.inr ⟨ht, Or.inl h4⟩⟩
    · right; right; right
      exact ⟨Option.some.inj (pure_ne he), h3, Or.inr ⟨ht, Or.inr h5⟩⟩
    · right; left; exact Option.some.inj (pure_ne he)
    · right; left; exact Option.some.inj (pure_ne he)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
section Partial
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
end Partial
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
section Partial
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g))
end Partial
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
section Partial
variable {x' : Experiment Θ × ℕ} {g : Hist Θ} (hx : x'.1 ≠ σE) (hg : g ≠ [])
  (hlen : g.length + 1 ≤ N) (hnr : ¬ Revealed (x' :: g)) (hS : (St (x' :: g)).Nonempty)
end Partial
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
section Recv
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (lx : Experiment Θ × ℕ → PMF A)
end Recv
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem pi_single_eq (θs : Θ) : (fun θ : Θ => if θ = θs then (1 : ℝ) else 0) = Pi.single θs 1 := by
  funext θ; by_cases h : θ = θs <;> simp [h, Pi.single_apply]
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem disc_single_one' (G : SenderStrategy Θ) (hwf : WellFormed G) (t : ℕ)
    (x : Experiment Θ × ℕ) : G.disclose t [x] ∅ = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext D
  simp only [PMF.mem_support_iff, Set.mem_singleton_iff]
  constructor
  · intro hD
    have := hwf t [x] D hD
    simp only [List.length_singleton, Nat.sub_self] at this
    ext i; simp only [Finset.notMem_empty, iff_false]
    intro hi; have := this hi; simp at this <;> omega
  · rintro rfl
    intro h0
    have hs : ∑' D, G.disclose t [x] D = 1 := PMF.tsum_coe _
    rw [ENNReal.tsum_eq_zero.2] at hs
    · exact zero_ne_one hs
    · intro D
      by_contra hD
      have := hwf t [x] D hD
      simp only [List.length_singleton, Nat.sub_self] at this
      have hD0 : D = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; have := this hi; simp at this <;> omega
      exact hD (hD0 ▸ h0)
noncomputable def cH (x' : Experiment Θ × ℕ) : Hist Θ :=
  [x', (ejAt E Jf [x'], ocode Θ (none : Option A))] ++ List.replicate (N - 1) (unifE, 0)
theorem chainOut_single (x' : Experiment Θ × ℕ) : chainOut (ejAt E Jf) [x'] = none := by
  unfold chainOut
  simp only [List.reverse_singleton, chainR]
  split_ifs <;> simp_all [chainR]
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem D_empty_of_disclosed {y : Experiment Θ × ℕ} {r : Hist Θ} {D : Finset ℕ}
    (hd : disclosed (y :: r) D = [y]) (hD : D ⊆ Finset.Icc 1 r.length) : D = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  have hi' := hD hi
  simp only [Finset.mem_Icc] at hi'
  have hmem : (r[i - 1]'(by omega), i) ∈ (r.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) := by
    rw [List.mem_filter]
    refine ⟨?_, by simpa using hi⟩
    rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
    refine ⟨hi'.1, ?_⟩
    simp only [List.getElem?_eq_getElem (show i - 1 < r.length by omega)]
  simp only [disclosed, List.cons.injEq, true_and, List.map_eq_nil_iff] at hd
  rw [hd] at hmem; simp at hmem
theorem ejAt_support {h : Hist Θ} {θ : Θ} {s : ℕ} (hs : ejAt E Jf h θ s ≠ 0) :
    ∃ o : Option A, s = ocode Θ o := by
  unfold ejAt ejE at hs
  rw [← PMF.mem_support_iff, PMF.support_map] at hs
  obtain ⟨o, -, ho⟩ := hs
  exact ⟨o, ho.symm⟩
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem stratStep_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ) :
    ∀ (ys pre : Hist Θ), pre ≠ [] → stratStep (forced G s) t pre ys = stratStep G t pre ys := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro pre hpre
    simp only [stratStep]
    rw [forced_next_of _ _ _ _ (fun e he => by
      rw [hs e he]; exact (List.length_pos_iff.2 hpre).ne), ih _ (by simp)]
theorem disc_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) : (forced G s).disclose t h = G.disclose t h :=
  forced_disc_of _ _ _ _ (fun D hD => by
    have := hs _ hD; simp only at this; exact (List.length_pos_iff.2 hne).ne' this)
theorem next_forced0 (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 = 0) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) : (forced G s).next t h = G.next t h :=
  forced_next_of _ _ _ _ (fun e he => by rw [hs e he]; exact (List.length_pos_iff.2 hne).ne)
section Head
variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
end Head
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
section Head
variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
end Head
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
theorem LexData_exists_of_S_ne {K : Type*} [LinearOrder K] [WellFoundedLT K] {p : PMF ℕ}
    (L : Infra.LexData Θ K p) {X : Set (Play Θ)} (h : L.S X ≠ 0) : ∃ P ∈ X, L.w P ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold Infra.LexData.S
  refine ENNReal.tsum_eq_zero.2 fun P => ?_
  by_cases hP : P ∈ X
  · rw [Set.indicator_of_mem hP]; exact hn P hP
  · exact Set.indicator_of_notMem hP _
section Head
variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
end Head
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
noncomputable def numB (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  b θ * (p0 + pm * c θ) + pN * J θ none
theorem ejE_apply_ocode {J : Θ → Option A → ℝ} {b : Θ → ℝ} {θ : Θ} (hb : 0 < b θ)
    (hJ0 : ∀ o, 0 ≤ J θ o) (hJ1 : ∑ o, J θ o = b θ) (o : Option A) :
    ejE J b θ (ocode Θ o) = ENNReal.ofReal (J θ o / b θ) := by
  have hw : (∀ o, 0 ≤ J θ o / b θ) ∧ ∑ o, J θ o / b θ = 1 :=
    ⟨fun o => div_nonneg (hJ0 o) hb.le, by rw [← Finset.sum_div, hJ1, div_self hb.ne']⟩
  unfold ejE
  rw [PMF.map_apply]
  rw [tsum_eq_single o]
  · rw [if_pos rfl, vecPMF_apply hw]
  · intro o' ho'
    rw [if_neg (fun h => ho' (ocode_inj h).symm)]
section Head
variable {x' : Experiment Θ × ℕ} (hx : x'.1 ≠ σE) (hnr : ¬ Revealed [x'])
end Head
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace FixedPt2
variable {Θ A Y : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def dom (Θ A : Type*) [Fintype Θ] [Fintype A] (K : Set Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  stdSimplex ℝ A ×ˢ (Set.Icc (0 : Θ → ℝ) 1 ×ˢ K)
theorem dom_compact {K : Set Y} (hK : IsCompact K) : IsCompact (dom Θ A K) :=
  (isCompact_stdSimplex (𝕜 := ℝ) (ι := A)).prod (isCompact_Icc.prod hK)
theorem dom_convex {K : Set Y} (hK : Convex ℝ K) : Convex ℝ (dom Θ A K) :=
  (convex_stdSimplex ℝ A).prod ((convex_Icc _ _).prod hK)
def val (E : Environment Θ A) (l : A → ℝ) : ℝ := ∑ a, l a * E.us a
theorem continuous_val (E : Environment Θ A) : Continuous (val E) := by
  unfold val
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
def corr (E : Environment Θ A) (K : Set Y) (f : ℝ → Y → ℝ) (β : (Θ → ℝ) → Y → (Θ → ℝ))
    (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) : Set ((A → ℝ) × (Θ → ℝ) × Y) :=
  {z | z ∈ dom Θ A K ∧ (∀ a, z.1 a ≠ 0 → a ∈ E.Astar (β x.2.1 x.2.2)) ∧
    (∀ θ, w θ < val E x.1 → z.2.1 θ = 1) ∧ (∀ θ, val E x.1 < w θ → z.2.1 θ = 0) ∧
    (∀ y' ∈ K, f (val E x.1) y' ≤ f (val E x.1) z.2.2)}
theorem astar_ne [Nonempty A] (E : Environment Θ A) (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => E.recvPayoff π a)
    Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
theorem corr_nonempty [Nonempty A] (E : Environment Θ A) {K : Set Y} (hKne : K.Nonempty)
    (hKc : IsCompact K) {f : ℝ → Y → ℝ} (hf : Continuous fun q : ℝ × Y => f q.1 q.2)
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ) (x : (A → ℝ) × (Θ → ℝ) × Y) :
    (corr E K f β w x).Nonempty := by
  classical
  obtain ⟨a0, ha0⟩ := astar_ne E (β x.2.1 x.2.2)
  have hcont : ContinuousOn (f (val E x.1)) K :=
    (hf.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  obtain ⟨y0, hy0K, hy0⟩ := hKc.exists_isMaxOn hKne hcont
  refine ⟨(Pi.single a0 1, fun θ => if w θ < val E x.1 then 1 else 0, y0),
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hy0K⟩, ?_, ?_, ?_, fun y' hy' => hy0 hy'⟩
  · intro a; by_cases h : a = a0 <;> simp [h]
  · simp
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro θ; by_cases h : w θ < val E x.1 <;> simp [h]
  · intro a ha
    by_cases h : a = a0
    · rw [h]; exact ha0
    · simp [h] at ha
  · intro θ h; simp [h]
  · intro θ h; simp [not_lt.2 h.le]
theorem corr_convex (E : Environment Θ A) {K : Set Y} (hKconv : Convex ℝ K) {f : ℝ → Y → ℝ}
    (hfc : ∀ v, ConcaveOn ℝ K (f v)) (β : (Θ → ℝ) → Y → (Θ → ℝ)) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : Convex ℝ (corr E K f β w x) := by
  intro y hy z hz s t hs ht hst
  refine ⟨dom_convex hKconv hy.1 hz.1 hs ht hst, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
    by_cases hya : y.1 a = 0
    · rw [hya, mul_zero, zero_add] at ha
      exact hz.2.1 a (right_ne_zero_of_mul ha)
    · exact hy.2.1 a hya
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.1 θ h, hz.2.2.1 θ h]; linarith
  · intro θ h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hy.2.2.2.1 θ h, hz.2.2.2.1 θ h]; simp
  · intro y' hy'
    have h1 := hy.2.2.2.2 y' hy'
    have h2 := hz.2.2.2.2 y' hy'
    have hc := (hfc (val E x.1)).2 hy.1.2.2 hz.1.2.2 hs ht hst
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc ⊢
    calc f (val E x.1) y' = s * f (val E x.1) y' + t * f (val E x.1) y' := by
          rw [← add_mul, hst, one_mul]
      _ ≤ s * f (val E x.1) y.2.2 + t * f (val E x.1) z.2.2 := by gcongr
      _ ≤ _ := hc
theorem continuous_recv (E : Environment Θ A) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (a : A) :
    Continuous fun q : (Θ → ℝ) × Y => E.recvPayoff (β q.1 q.2) a := by
  unfold Environment.recvPayoff
  exact continuous_finsetSum _ fun θ _ => ((continuous_apply θ).comp hβ).mul continuous_const
theorem corr_limit (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    {x : ℕ → (A → ℝ) × (Θ → ℝ) × Y} {x0 : (A → ℝ) × (Θ → ℝ) × Y}
    (hx : Tendsto x atTop (𝓝 x0)) {y : ℕ → (A → ℝ) × (Θ → ℝ) × Y}
    (hy : ∀ n, y n ∈ corr E K f β w (x n))
    {y0 : (A → ℝ) × (Θ → ℝ) × Y} (hy0 : Tendsto y atTop (𝓝 y0)) : y0 ∈ corr E K f β w x0 := by
  have hx1 : Tendsto (fun n => (x n).1) atTop (𝓝 x0.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun n => (x n).2) atTop (𝓝 x0.2) := (continuous_snd.tendsto _).comp hx
  have hy1 : ∀ a, Tendsto (fun n => (y n).1 a) atTop (𝓝 (y0.1 a)) := fun a =>
    ((continuous_apply a).tendsto _).comp ((continuous_fst.tendsto _).comp hy0)
  have hy2 : ∀ θ, Tendsto (fun n => (y n).2.1 θ) atTop (𝓝 (y0.2.1 θ)) := fun θ =>
    ((continuous_apply θ).tendsto _).comp
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hy0))
  have hy3 : Tendsto (fun n => (y n).2.2) atTop (𝓝 y0.2.2) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hy0)
  have hv : Tendsto (fun n => val E (x n).1) atTop (𝓝 (val E x0.1)) :=
    ((continuous_val E).tendsto _).comp hx1
  have hx2' : Tendsto (fun n => ((x n).2.1, (x n).2.2)) atTop (𝓝 (x0.2.1, x0.2.2)) := hx2
  refine ⟨(dom_compact hKc).isClosed.mem_of_tendsto hy0 (Eventually.of_forall fun n => (hy n).1),
    ?_, ?_, ?_, ?_⟩
  · intro a ha a'
    have hev : ∀ᶠ n in atTop, (y n).1 a ≠ 0 :=
      (hy1 a).eventually (isOpen_ne.mem_nhds ha)
    have hle : ∀ᶠ n in atTop, E.recvPayoff (β (x n).2.1 (x n).2.2) a' ≤
        E.recvPayoff (β (x n).2.1 (x n).2.2) a :=
      hev.mono fun n hn => (hy n).2.1 a hn a'
    exact le_of_tendsto_of_tendsto (((continuous_recv E hβ a').tendsto _).comp hx2')
      (((continuous_recv E hβ a).tendsto _).comp hx2') hle
  · intro θ h
    have hev : ∀ᶠ n in atTop, w θ < val E (x n).1 := hv.eventually (lt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 1 := hev.mono fun n hn => (hy n).2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro θ h
    have hev : ∀ᶠ n in atTop, val E (x n).1 < w θ := hv.eventually (gt_mem_nhds h)
    have : ∀ᶠ n in atTop, (y n).2.1 θ = 0 := hev.mono fun n hn => (hy n).2.2.2.1 θ hn
    exact tendsto_nhds_unique (hy2 θ) (tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm))
  · intro y' hy'
    have h1 : Tendsto (fun n => f (val E (x n).1) y') atTop (𝓝 (f (val E x0.1) y')) :=
      ((hf.tendsto (val E x0.1, y')).comp (hv.prodMk_nhds tendsto_const_nhds) :)
    have h2 : Tendsto (fun n => f (val E (x n).1) (y n).2.2) atTop
        (𝓝 (f (val E x0.1) y0.2.2)) :=
      ((hf.tendsto (val E x0.1, y0.2.2)).comp (hv.prodMk_nhds hy3) :)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => (hy n).2.2.2.2 y' hy')
theorem corr_closed (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ)
    (x : (A → ℝ) × (Θ → ℝ) × Y) : IsClosed (corr E K f β w x) := by
  refine isClosed_of_closure_subset fun y0 hy0 => ?_
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hy0
  exact corr_limit E hKc hf hβ w tendsto_const_nhds hy hlim
theorem corr_uhc (E : Environment Θ A) {K : Set Y} (hKc : IsCompact K) {f : ℝ → Y → ℝ}
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) {β : (Θ → ℝ) → Y → (Θ → ℝ)}
    (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2) (w : Θ → ℝ) :
    UpperHemicontinuousOn (corr E K f β w) (dom Θ A K) := by
  intro x0 _
  refine UpperHemicontinuousAt.upperHemicontinuousWithinAt _ ?_
  exact UpperHemicontinuousAt.of_sequences (dom_compact hKc).isSeqCompact
    (Eventually.of_forall fun x y hy => hy.1)
    fun x hx y hy y0 hy0 => corr_limit E hKc hf hβ w hx hy hy0
theorem continuation_fixed_point2 [Nonempty A] (E : Environment Θ A) (K : Set Y)
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K) (f : ℝ → Y → ℝ)
    (hf : Continuous fun q : ℝ × Y => f q.1 q.2) (hfc : ∀ v, ConcaveOn ℝ K (f v))
    (β : (Θ → ℝ) → Y → (Θ → ℝ)) (hβ : Continuous fun q : (Θ → ℝ) × Y => β q.1 q.2)
    (w : Θ → ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (y : Y), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ y ∈ K ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (β c y)) ∧
      (∀ θ, w θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < w θ → c θ = 0) ∧
      (∀ y' ∈ K, f (∑ a, l a * E.us a) y' ≤ f (∑ a, l a * E.us a) y) := by
  have hne : (dom Θ A K).Nonempty := by
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    obtain ⟨y0, hy0⟩ := hKne
    classical
    exact ⟨(Pi.single a0 1, 0, y0), ⟨fun a => by by_cases h : a = a0 <;> simp [h], by simp⟩,
      ⟨le_refl _, zero_le_one⟩, hy0⟩
  obtain ⟨x, hxK, hx⟩ := FanGlicksberg.kakutani_fan_glicksberg (dom Θ A K) hne (dom_compact hKc)
    (dom_convex hKconv) (corr E K f β w) (corr_uhc E hKc hf hβ w) (fun x _ y hy => hy.1)
    (fun x _ => corr_nonempty E hKne hKc hf β w x) (fun x _ => corr_convex E hKconv hfc β w x)
    (fun x _ => corr_closed E hKc hf hβ w x)
  exact ⟨x.1, x.2.1, x.2.2, hx.1.1.1, hx.1.1.2, fun θ => ⟨hx.1.2.1.1 θ, hx.1.2.1.2 θ⟩, hx.1.2.2,
    hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
end FixedPt2
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)
noncomputable def numBc (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  b θ * (p0 + pm * max 0 (min 1 (c θ))) + pN * max 0 (J θ none)
noncomputable def betaB (p0 pm pN : ℝ) (b c : Θ → ℝ) (J : Θ → Option A → ℝ) (θ : Θ) : ℝ :=
  numBc p0 pm pN b c J θ / ∑ θ', numBc p0 pm pN b c J θ'
theorem numBc_eq {p0 pm pN : ℝ} {b c : Θ → ℝ} {J : Θ → Option A → ℝ}
    (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) (hJ : ∀ θ, 0 ≤ J θ none) :
    numBc p0 pm pN b c J = numB p0 pm pN b c J := by
  funext θ
  unfold numBc numB
  rw [min_eq_right (hc θ).2, max_eq_right (hc θ).1, max_eq_right (hJ θ)]
theorem betaB_cont {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) :
    Continuous (fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => betaB p0 pm pN b q.1 q.2) := by
  have hcl : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => max 0 (min 1 (q.1 θ)) :=
    fun θ => continuous_const.max (continuous_const.min ((continuous_apply θ).comp continuous_fst))
  have hJc : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) => max 0 (q.2 θ none) :=
    fun θ => continuous_const.max ((continuous_apply none).comp
      ((continuous_apply θ).comp continuous_snd))
  have hnum : ∀ θ, Continuous fun q : (Θ → ℝ) × (Θ → Option A → ℝ) =>
      numBc p0 pm pN b q.1 q.2 θ := fun θ =>
    (continuous_const.mul (continuous_const.add (continuous_const.mul (hcl θ)))).add
      (continuous_const.mul (hJc θ))
  refine continuous_pi fun θ => ?_
  unfold betaB
  refine Continuous.div (hnum θ) (continuous_finset_sum _ fun θ' _ => hnum θ') fun q => ?_
  refine ne_of_gt (lt_of_lt_of_le (show 0 < ∑ θ', b θ' * p0 by
    rw [← Finset.sum_mul, hb.2, one_mul]; exact hp0) (Finset.sum_le_sum fun θ' _ => ?_))
  unfold numBc
  have h1 := hb.1 θ'
  have h2 : 0 ≤ max 0 (min 1 (q.1 θ')) := le_max_left _ _
  have h3 : 0 ≤ max 0 (q.2 θ' none) := le_max_left _ _
  nlinarith [mul_nonneg hpm h2, mul_nonneg hpN h3, mul_nonneg h1 (mul_nonneg hpm h2)]
theorem naiveBelief_simplex_of {x' : Experiment Θ × ℕ} (hZ : ∑ θ, naiveLik E [x'] θ ≠ 0) :
    naiveBelief E [x'] ∈ stdSimplex ℝ Θ := by
  have hnn : ∀ θ, 0 ≤ naiveLik E [x'] θ := fun θ => by
    unfold naiveLik
    exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
  refine ⟨fun θ => div_nonneg (hnn θ) (Finset.sum_nonneg fun θ _ => hnn θ), ?_⟩
  unfold naiveBelief
  rw [← Finset.sum_div, div_self hZ]
variable (p : PMF ℕ) (N : ℕ)
theorem naiveBelief_nonneg' (x' : Experiment Θ × ℕ) (θ : Θ) : 0 ≤ naiveBelief E [x'] θ := by
  by_cases hZ : ∑ θ, naiveLik E [x'] θ = 0
  · unfold naiveBelief; rw [hZ, div_zero]
  · exact (naiveBelief_simplex_of E hZ).1 θ
theorem lpObj_concave (v : ℝ) (b : Θ → ℝ) : ConcaveOn ℝ (LP.jointSet E b) (LP.lpObj E v) := by
  refine ⟨LP.convex_jointSet E b, fun J _ J' _ c d _ _ _ => le_of_eq ?_⟩
  rw [LP.lpObj_add, LP.lpObj_smul, LP.lpObj_smul]; rfl
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
noncomputable def postList (b : Θ → ℝ) (ext : Hist Θ) : Θ → ℝ :=
  ext.foldl (fun μ x => postOf μ x.1 x.2) b
theorem postList_nil (b : Θ → ℝ) : postList b [] = b := rfl
theorem postList_cons (b : Θ → ℝ) (x : Experiment Θ × ℕ) (ext : Hist Θ) :
    postList b (x :: ext) = postList (postOf b x.1 x.2) ext := rfl
theorem sum_simplex_mul {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) (c : ℝ) : ∑ θ, b θ * c = c := by
  rw [← Finset.sum_mul, hb.2, one_mul]
theorem summable_bdd_pmf {Z : Type*} (q : PMF Z) (φ : Z → ℝ) (C : ℝ) (hC : ∀ z, |φ z| ≤ C) :
    Summable fun z => (q z).toReal * φ z := summable_mul q ⟨C, hC⟩
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem expect_congr_support {X : Type*} (q : PMF X) {f g : X → ℝ}
    (h : ∀ x, q x ≠ 0 → f x = g x) : expect q f = expect q g := by
  unfold expect
  refine tsum_congr fun x => ?_
  by_cases hx : q x = 0
  · simp [hx]
  · rw [h x hx]
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)
theorem naiveLik_nonneg' (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
theorem naiveLik_snoc' (h : Hist Θ) (y : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E (h ++ [y]) θ = naiveLik E h θ * (y.1 θ y.2).toReal := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]
theorem naiveLik_append (h ext : Hist Θ) (θ : Θ) :
    naiveLik E (h ++ ext) θ = naiveLik E h θ * (ext.map fun x => ((x.1 θ) x.2).toReal).prod := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]
theorem sum_naiveLik_ne_of_append {h ext : Hist Θ} (hZ : ∑ θ, naiveLik E (h ++ ext) θ ≠ 0) :
    ∑ θ, naiveLik E h θ ≠ 0 := by
  intro h0
  have hz : ∀ θ, naiveLik E h θ = 0 := fun θ =>
    (Finset.sum_eq_zero_iff_of_nonneg fun θ _ => naiveLik_nonneg' E h θ).1 h0 θ (Finset.mem_univ θ)
  apply hZ
  simp [naiveLik_append, hz]
theorem postOf_naive {h : Hist Θ} {y : Experiment Θ × ℕ}
    (hZ : ∑ θ, naiveLik E (h ++ [y]) θ ≠ 0) :
    postOf (naiveBelief E h) y.1 y.2 = naiveBelief E (h ++ [y]) := by
  have hZ0 := sum_naiveLik_ne_of_append E hZ
  funext θ
  unfold postOf naiveBelief
  simp only [naiveLik_snoc']
  rw [div_mul_eq_mul_div]
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ0]
theorem postList_naive : ∀ (ext h : Hist Θ), ∑ θ, naiveLik E (h ++ ext) θ ≠ 0 →
    postList (naiveBelief E h) ext = naiveBelief E (h ++ ext) := by
  intro ext
  induction ext with
  | nil => intro h _; simp [postList_nil]
  | cons y ext ih =>
    intro h hZ
    have hZ1 : ∑ θ, naiveLik E (h ++ [y]) θ ≠ 0 :=
      sum_naiveLik_ne_of_append E (ext := ext) (by simpa [List.append_assoc] using hZ)
    rw [postList_cons, postOf_naive E hZ1, ih _ (by simpa [List.append_assoc] using hZ)]
    simp [List.append_assoc]
theorem sum_naiveLik_pos {h : Hist Θ} (hS : (St h).Nonempty) : 0 < ∑ θ, naiveLik E h θ := by
  obtain ⟨θ, hθ⟩ := hS
  exact lt_of_lt_of_le (naiveLik_pos E h θ (mem_St.1 hθ))
    (Finset.single_le_sum (fun θ _ => naiveLik_nonneg' E h θ) (Finset.mem_univ θ))
theorem naiveBelief_simplex' {h : Hist Θ} (hS : (St h).Nonempty) :
    naiveBelief E h ∈ stdSimplex ℝ Θ := by
  have hZ := sum_naiveLik_pos E hS
  refine ⟨fun θ => div_nonneg (naiveLik_nonneg' E h θ) hZ.le, ?_⟩
  unfold naiveBelief
  rw [← Finset.sum_div, div_self hZ.ne']
theorem mem_St_of_naiveBelief {h : Hist Θ} {θ : Θ} (hθ : naiveBelief E h θ ≠ 0) : θ ∈ St h := by
  rw [mem_St]
  intro x hx h0
  apply hθ
  unfold naiveBelief naiveLik
  rw [List.prod_eq_zero (List.mem_map.2 ⟨x, hx, by simp [h0]⟩)]
  simp
variable (N : ℕ) (v0 : Experiment Θ × ℕ → ℝ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A)
def Special (S : Hist Θ) : Prop :=
  S.length ≤ 1 ∨ (1 ≤ d.m (hd S) ∧ S.tail = List.replicate (d.m (hd S)) unifP) ∨ Revealed S ∨
    d.Ntop = some (S.length - 1)
theorem flD_one_of_last {G : SenderStrategy Θ} {P : Play Θ} {pre : Hist Θ}
    {y : Experiment Θ × ℕ} (hsplit : P.hs = pre ++ [y]) (hpl : pre.length = P.t) (hpne : pre ≠ [])
    (hnext : G.next P.t pre (some y.1) = 0) (hy : y.1 ≠ revE) (hz : y.1 ≠ zrevE A) :
    flD A P.t (devs G P) = 1 := by
  have ht1 : 1 ≤ P.t := by
    rw [← hpl]; exact List.length_pos_iff.2 hpne
  have hdevs : devsQ G P.t P.hs P.D =
      prefDevs G P.t pre ++ ((P.t, SAct.exp y.1 y.2) :: (stopDevs G P.t P.hs ++
        discDevs G P.t P.hs P.D)) := by
    unfold devsQ
    rw [hsplit, prefDevs_snoc _ _ _ hpne, if_pos hnext, hpl, ← hsplit]
    simp
  have hmem : (P.t, SAct.exp y.1 y.2) ∈ devsQ G P.t P.hs P.D := by
    rw [hdevs]; simp
  have hexh : Bnd.exh P.t (devs G P) = 1 := by
    unfold Bnd.exh; rw [if_pos ⟨ht1, y.1, y.2, by rw [devs_eq]; exact hmem⟩]
  have hfirst : firstExp P.t (devs G P) = some y.1 := by
    rw [devs_eq, hdevs, firstExp_append_none _ _ _ (firstExp_none _ _ fun e he => by
      have := prefDevs_pos _ _ pre e he; omega), firstExp_cons_self]
  unfold flD
  rw [if_pos ⟨hexh, by rw [hfirst]; exact fun h => hy (Option.some.inj h),
    by rw [hfirst]; exact fun h => hz (Option.some.inj h)⟩]
structure DomHyp (E : Environment Θ A) (p : PMF ℕ) (d : DData Θ A) : Prop where
  hVH : ∀ x, 1 ≤ d.m x → d.vL x ≤ d.vH x
  hImit : ∀ x, 1 ≤ d.m x → imitVal E d [x] ≤ d.vH x
  hmax : ∀ N, d.Ntop = some N → ∀ t, N < t → p t = 0
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem RtD_le_vH (H : DomHyp E p d) {t : ℕ} (hpt : p t ≠ 0) {pre : Hist Θ} (hpne : pre ≠ [])
    (hpl : pre.length = t) (hS : (St pre).Nonempty) (hnr : ¬ Revealed pre)
    (hneed : need d pre = 1)
    (hcond : (IsTop d t ∧ LP.lpVal E (d.vL (hd pre)) (naiveBelief E pre) ≤ d.vH (hd pre)) ∨
      (¬ IsTop d t ∧ ((pre.length = 1 ∧ t = d.m (hd pre)) ∨ imitVal E d pre ≤ d.vH (hd pre))))
    (D' : Finset ℕ) : RtD E d (disclosed (pre ++ [unifP]) D') ≤ d.vH (hd pre) := by
  classical
  set hs := pre ++ [unifP] with hhs
  have hm1 : 1 ≤ d.m (hd pre) := by unfold need at hneed; omega
  have hhd : hd (disclosed hs D') = hd pre := by
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hpne
    obtain ⟨g, hg⟩ := disclosed_cons x (r ++ [unifP]) D'
    rw [hhs, List.cons_append, hg]; rfl
  have hShs : St hs = St pre := St_snoc_unif pre
  have hsub : St hs ⊆ St (disclosed hs D') := St_disclosed hs D'
  have hb : naiveBelief E pre ∈ stdSimplex ℝ Θ := naiveBelief_simplex' E hS
  have himit_le : imitVal E d pre ≤ d.vH (hd pre) := by
    rcases hcond with ⟨ht, hl⟩ | ⟨ht, (⟨h1, h2⟩ | h2)⟩
    · exact (LP.sum_max_le_lpVal E _ hb).trans hl
    · obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hpne
      have hr : r = [] := by simpa using h1
      subst hr
      exact H.hImit x hm1
    · exact h2
  unfold RtD
  rw [hhd]
  split_ifs with h1 h2 h3 h4
  · exact H.hVH _ hm1
  · exact le_refl _
  · exact absurd h3 (not_revealed_mono (hShs ▸ hsub) hS hnr)
  ·
    have hlen := disclosed_length_le hs D'
    have hN := H.hmax _ h4
    have htN : t ≤ (disclosed hs D').length - 1 := by
      by_contra hc; exact hpt (hN t (by omega))
    have h5 : hs.length = t + 1 := by rw [hhs]; simp [hpl]
    have hl : (disclosed hs D').length = hs.length := by omega
    have hfull := disclosed_full hl
    rw [hfull]
    have htop : IsTop d t := by
      unfold IsTop; rw [h4, hl]; simp [hhs, hpl]
    rcases hcond with ⟨-, hl'⟩ | ⟨hnt, -⟩
    · rw [hhs, naiveBelief_snoc_unif]
      exact (LP.uBar_le_lpVal E _ hb).trans hl'
    · exact absurd htop hnt
  ·
    have hSd : (St (disclosed hs D')).Nonempty := by
      obtain ⟨θ, hθ⟩ := hS; exact ⟨θ, hsub (hShs ▸ hθ)⟩
    have hle : E.uState (thG E (disclosed hs D')) ≤ imitVal E d pre := by
      unfold imitVal
      calc E.uState (thG E (disclosed hs D'))
          = ∑ θ, naiveBelief E pre θ * E.uState (thG E (disclosed hs D')) := by
            rw [← Finset.sum_mul, hb.2, one_mul]
        _ ≤ ∑ θ, naiveBelief E pre θ * max (E.uState θ) (d.vL (hd pre)) := by
            refine Finset.sum_le_sum fun θ _ => ?_
            by_cases h0 : naiveBelief E pre θ = 0
            · rw [h0, zero_mul, zero_mul]
            · refine mul_le_mul_of_nonneg_left ?_ (hb.1 θ)
              have hθ : θ ∈ St pre := mem_St_of_naiveBelief E h0
              exact (thG_le E hSd (hsub (hShs ▸ hθ))).trans (le_max_left _ _)
    exact hle.trans himit_le
theorem dominance (H : DomHyp E p d) {S : Hist Θ} {P : Play Θ} (hP : P ∈ recvInfo p S)
    (htot : tot (devs (GD E d) P) = 0) (hfl : flD A P.t (devs (GD E d) P) = 0) :
    Special d S := by
  classical
  obtain ⟨hF, hdS⟩ := hP
  have hnd : nDisc (devsQ (GD E d) P.t P.hs P.D) = 0 := by
    unfold tot at htot; rw [devs_eq] at htot; omega
  have hnst : nStop (stopDevs (GD E d) P.t P.hs) = 0 := by
    unfold tot at htot; rw [devs_eq, nStop_devsQ] at htot; omega
  have hDisc := disclose_ne_of_nDisc hnd
  have hns := stopDevs_nil_of_nStop hnst
  have hS : (St P.hs).Nonempty := ⟨P.θ, mem_St.2 hF.2.2.2.1⟩
  have hne : P.hs ≠ [] := hF.2.1
  obtain ⟨x, r, hxr⟩ := List.exists_cons_of_ne_nil hne
  have hdisc_def : (GD E d).disclose P.t P.hs P.D = discD E d P.t P.hs P.D := rfl
  rw [hdisc_def] at hDisc
  unfold discD at hDisc
  by_cases c1 : P.hs.length ≤ 1
  ·
    left
    rw [← hdS]; exact (disclosed_length_le _ _).trans c1
  rw [if_neg c1] at hDisc
  by_cases c2 : ∃ x s, P.hs = [x, (revE, s)] ∧ ¬ IsTop d P.t
  ·
    rw [dif_pos c2] at hDisc
    have hsup := mixD_support hDisc
    obtain ⟨x0, s0, hx0, -⟩ := c2
    rcases hsup with hD | hD
    · left; rw [← hdS, hD, hx0, disclosed_empty]; simp
    · right; right; left
      rw [← hdS, hD]
      have : disclosed P.hs {1} = P.hs := by
        rw [hx0]; simp [disclosed]
      rw [this, hx0]
      have h' : [x0, (revE, s0)] = [x0] ++ [(revE, s0)] := rfl
      rw [h']
      exact revealed_of_revE (by rw [← h', ← hx0]; exact hS)
  rw [dif_neg c2] at hDisc
  by_cases c3 : IsTop d P.t ∧ P.hs.length = P.t + 1 ∧ chainOut (ejAt E d) P.hs ≠ none
  ·
    rw [if_pos c3] at hDisc
    have hD := pure_ne hDisc
    unfold chainD at hD
    split_ifs at hD with e1 e2 e3
    · right; left
      rw [← hdS, hD, disclosed_certD d hne e2.1]
      exact ⟨e2.2, rfl⟩
    · left; rw [← hdS, hD, hxr, disclosed_empty]; simp
    · right; left
      rw [← hdS, hD, disclosed_certD d hne e3.1]
      exact ⟨e3.2.1, rfl⟩
    · right; right; right
      rw [← hdS, hD, disclosed_allD, c3.2.1]
      have := c3.1; unfold IsTop at this; simpa using this
  rw [if_neg c3] at hDisc
  by_cases c4 : Revealed P.hs
  ·
    rw [if_pos c4] at hDisc
    have hD := pure_ne hDisc
    unfold revD at hD
    split_ifs at hD with e1 e2 e3
    · right; right; left; rw [← hdS, hD, disclosed_allD]; exact c4
    · right; left
      rw [← hdS, hD, disclosed_certD d hne e1.1]
      exact ⟨e1.2, rfl⟩
    · right; right; left; rw [← hdS, hD, disclosed_allD]; exact c4
    · left; rw [← hdS, hD, hxr, disclosed_empty]; simp
  ·
    rw [if_neg c4] at hDisc
    have hD := pure_ne hDisc
    have hfull : P.hs.length = P.t + 1 := by
      have h3 := hF.2.2.1
      by_contra hc
      have hlt : P.hs.length ≤ P.t := by omega
      have hnone : nextD E d P.t P.hs none ≠ 0 := fun h0 => hns ⟨hlt, h0⟩
      rcases nextD_none d E hnone with h | h
      · omega
      · exact c4 h
    set pre := P.hs.dropLast with hpre
    set y := P.hs.getLast hne with hy
    have hsplit : P.hs = pre ++ [y] := (List.dropLast_append_getLast hne).symm
    have hpl : pre.length = P.t := by
      rw [hpre, List.length_dropLast]; omega
    have hpne : pre ≠ [] := by
      intro h0; rw [h0] at hpl
      simp at hpl; apply c1; omega
    have hyθ : y.1 P.θ y.2 ≠ 0 := hF.2.2.2.1 y (by rw [hsplit]; simp)
    have hSy : (St (pre ++ [y])).Nonempty := hsplit ▸ hS
    have hyrev : y.1 ≠ revE := by
      intro he; apply c4
      obtain ⟨y1, y2⟩ := y
      simp only at he; subst he
      rw [hsplit]; exact revealed_of_revE hSy
    have hyz : y.1 ≠ zrevE A := by
      intro he; apply c4
      obtain ⟨y1, y2⟩ := y
      simp only at he; subst he
      rw [hsplit]; exact revealed_of_zrevE E hSy
    have hnext : nextD E d P.t pre (some y.1) ≠ 0 := by
      intro h0
      have := flD_one_of_last (G := GD E d) (P := P) hsplit hpl hpne h0 hyrev hyz
      omega
    have hSpre : (St pre).Nonempty := by
      obtain ⟨θ, hθ⟩ := hS
      exact ⟨θ, St_mono (fun z hz => by rw [hsplit]; exact List.mem_append_left _ hz) hθ⟩
    have hnrp : ¬ Revealed pre := fun h => c4 (hsplit ▸ Revealed_of_snoc hSy h)
    rcases nextD_last d E hpl hnrp hnext with ⟨ht, hc, he⟩ | he | ⟨ht, he⟩ | ⟨he, hneed, hcond⟩
    · exfalso
      have hy2 : y.2 = 0 := by rw [he] at hyθ; exact unifE_ne hyθ
      apply c3
      refine ⟨ht, hfull, ?_⟩
      have : y = unifP := by
        obtain ⟨y1, y2⟩ := y; simp only at he hy2; rw [he, hy2]; rfl
      rw [hsplit, this]
      unfold unifP
      rw [chainOut_snoc_unif]; exact hc
    · exact absurd he hyrev
    · exfalso
      apply c3
      refine ⟨ht, hfull, ?_⟩
      have hne' : (ejAt E d pre, y.2) ≠ ((unifE : Experiment Θ), 0) := by
        intro h; exact ejE_ne_unifE E _ _ (congrArg Prod.fst h)
      have : y = (ejAt E d pre, y.2) := by
        obtain ⟨y1, y2⟩ := y; simp only at he; rw [he]
      rw [hsplit, this, chainOut_snoc_ej _ _ hpne _ hne']
      simp
    ·
      have hy2 : y.2 = 0 := by rw [he] at hyθ; exact unifE_ne hyθ
      have hyU : y = unifP := by
        obtain ⟨y1, y2⟩ := y; simp only at he hy2; rw [he, hy2]; rfl
      have hhs : P.hs = pre ++ [unifP] := by rw [hsplit, hyU]
      have hm1 : 1 ≤ d.m (hd pre) := by unfold need at hneed; omega
      have hcert : Certified d P.hs := by
        unfold Certified
        rw [hhs, hd_append hpne, nU_snoc_unif hpne]
        unfold need at hneed; omega
      have hhd : hd P.hs = hd pre := by rw [hhs, hd_append hpne]
      have hvals : ∀ D' ∈ (allD P.hs).powerset,
          RtD E d (disclosed P.hs D') ≤ RtD E d (disclosed P.hs (certD d P.hs)) := by
        intro D' _
        have hc : RtD E d (disclosed P.hs (certD d P.hs)) = d.vH (hd pre) := by
          rw [disclosed_certD d hne hcert, hhd]
          unfold RtD
          rw [if_neg (by simp; omega), if_pos ⟨by rw [hd_cons]; exact hm1, by simp [hd_cons]⟩,
            hd_cons]
        rw [hc, hhs]
        exact RtD_le_vH d E p H hF.1 hpne hpl hSpre hnrp hneed hcond D'
      unfold argD at hD
      rw [if_pos ⟨hcert, hvals⟩] at hD
      right; left
      rw [← hdS, hD, disclosed_certD d hne hcert]
      exact ⟨by rw [hhd]; exact hm1, rfl⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
section Keys
variable (E : Environment Θ A)
theorem keyD_le_fl {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s') :
    flD A t s ≤ flD A t' s' := by
  unfold keyD at h
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem keyD_le_tot {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s')
    (h1 : flD A t s = flD A t' s') : tot s ≤ tot s' := by
  unfold keyD at h
  simp only [Prod.Lex.toLex_le_toLex, h1, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem keyD_le_dd {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s')
    (h1 : flD A t s = flD A t' s') (h2 : tot s = tot s') : dd (zrevE A) s ≤ dd (zrevE A) s' := by
  unfold keyD at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem keyD_le_cth {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s')
    (h1 : flD A t s = flD A t' s') (h2 : tot s = tot s')
    (h3 : dd (zrevE A) s = dd (zrevE A) s') :
    cth (zrevE A) (rkZ E) s ≤ cth (zrevE A) (rkZ E) s' := by
  unfold keyD at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
end Keys
theorem disclosed_Icc_append (x : Experiment Θ × ℕ) (g l : Hist Θ) :
    disclosed (x :: (g ++ l)) (Finset.Icc 1 g.length) = x :: g := by
  have key : ∀ (g l : Hist Θ) (k : ℕ), 1 ≤ k →
      ((g ++ l).zipIdx k).filter (fun y => decide (y.2 ∈ Finset.Icc k (k + g.length - 1))) =
        g.zipIdx k := by
    intro g
    induction g with
    | nil =>
      intro l k hk
      simp only [List.nil_append, List.length_nil, add_zero, List.zipIdx_nil]
      apply List.filter_eq_nil_iff.2
      intro y hy
      have := List.le_snd_of_mem_zipIdx hy
      simp only [Finset.mem_Icc, decide_eq_true_eq, not_and, not_le]
      omega
    | cons a g ih =>
      intro l k hk
      simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
      rw [List.filter_cons, if_pos (by simp)]
      congr 1
      have := ih l (k + 1) (by omega)
      rw [← this]
      apply List.filter_congr
      intro y hy
      have := List.le_snd_of_mem_zipIdx hy
      simp only [Finset.mem_Icc, decide_eq_decide]
      omega
  simp only [disclosed]
  congr 1
  have h := key g l 1 le_rfl
  simp only [add_tsub_cancel_left] at h
  rw [h]
  exact List.zipIdx_map_fst 1 g
theorem chainOut_unifs' (ej : Hist Θ → Experiment Θ) (h : Hist Θ) (k : ℕ) :
    chainOut ej (h ++ List.replicate k unifP) = chainOut ej h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    unfold unifP
    rw [chainOut_snoc_unif]
    exact ih
variable (E : Environment Θ A) (d : DData Θ A)
theorem chainOut_snoc_zrevE (h : Hist Θ) (s : ℕ) :
    chainOut (ejAt E d) (h ++ [(zrevE A, s)]) = none := by
  unfold chainOut
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, chainR]
  rw [if_neg, if_neg]
  · rintro ⟨-, h2⟩
    rw [List.reverse_reverse] at h2
    exact zrevE_ne_ejE E (d.Jf h) (naiveBelief E h) h2
  · intro h0
    exact zrevE_ne_unifE E (congrArg Prod.fst h0)
theorem St_unifs (h : Hist Θ) (k : ℕ) : St (h ++ List.replicate k unifP) = St h := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, St_snoc_unif, ih]
theorem nU_unifs {h : Hist Θ} (hne : h ≠ []) (k : ℕ) :
    nU (h ++ List.replicate k unifP) = nU h + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, nU_snoc_unif, ih]
    · ring
    · intro h0; exact hne (List.append_eq_nil_iff.1 h0).1
theorem revealed_unifs {h : Hist Θ} (hr : Revealed h) (k : ℕ) :
    Revealed (h ++ List.replicate k unifP) := by
  rwa [Revealed, St_unifs]
theorem thG_unifs (h : Hist Θ) (k : ℕ) : thG E (h ++ List.replicate k unifP) = thG E h := by
  have key : ∀ (S : Finset Θ) (h : Hist Θ), St h = S → thG E h =
      (if hne : S.Nonempty then Classical.choose (Finset.exists_min_image S (uRank E) hne)
        else E.prior.support_nonempty.choose) := by
    intro S h hS; subst hS; rfl
  rw [key _ _ (St_unifs h k), key _ _ rfl]
theorem nextD_rev {t : ℕ} {h : Hist Θ} (hk : h.length < t + 1)
    (hc : chainOut (ejAt E d) h = none) (hr : Revealed h) :
    nextD E d t h = if 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧
      E.uState (thG E h) < d.vH (hd h) then PMF.pure (some unifE) else PMF.pure none := by
  unfold nextD
  rw [if_neg (by omega), if_neg (fun h' => h'.2 hc), if_pos hr]
noncomputable def certLen (t : ℕ) (h : Hist Θ) : ℕ := by
  classical
  exact if 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧ E.uState (thG E h) < d.vH (hd h)
    then need d h else 0
theorem certLen_le (t : ℕ) (h : Hist Θ) : certLen E d t h ≤ t + 1 - h.length := by
  unfold certLen
  split_ifs with hc
  · exact hc.2.1
  · omega
theorem nextD_certStep {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hr : Revealed h)
    (hc : chainOut (ejAt E d) h = none) {i : ℕ} (hi : i < certLen E d t h) :
    nextD E d t (h ++ List.replicate i unifP) (some unifE) ≠ 0 := by
  have hcL := hi
  unfold certLen at hcL
  split_ifs at hcL with hcond
  · have hk : (h ++ List.replicate i unifP).length < t + 1 := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [nextD_rev E d hk (by rw [chainOut_unifs']; exact hc) (revealed_unifs hr i)]
    rw [if_pos]
    · simp [PMF.pure_apply]
    · have hnu := nU_unifs hne i
      have hhd : hd (h ++ List.replicate i unifP) = hd h := hd_append hne _
      unfold need at hcond hcL ⊢
      rw [hnu, hhd, thG_unifs]
      simp only [List.length_append, List.length_replicate]
      refine ⟨by omega, by omega, hcond.2.2⟩
  · omega
theorem nextD_certStop {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hr : Revealed h)
    (hc : chainOut (ejAt E d) h = none)
    (hk : (h ++ List.replicate (certLen E d t h) unifP).length ≤ t) :
    nextD E d t (h ++ List.replicate (certLen E d t h) unifP) none ≠ 0 := by
  have hk' : (h ++ List.replicate (certLen E d t h) unifP).length < t + 1 := by omega
  rw [nextD_rev E d hk' (by rw [chainOut_unifs']; exact hc) (revealed_unifs hr _)]
  rw [if_neg]
  · simp [PMF.pure_apply]
  · have hnu := nU_unifs hne (certLen E d t h)
    have hhd : hd (h ++ List.replicate (certLen E d t h) unifP) = hd h := hd_append hne _
    unfold need
    rw [hnu, hhd, thG_unifs]
    unfold certLen at hk ⊢
    simp only [List.length_append, List.length_replicate] at hk ⊢
    split_ifs at hk ⊢ with hcond
    · unfold need at hcond hk ⊢; rintro ⟨h1, -⟩; omega
    · intro hc'
      apply hcond
      unfold need
      refine ⟨by omega, by omega, hc'.2.2⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
theorem nextD_zrevE (t : ℕ) (h : Hist Θ) : nextD E d t h (some (zrevE A)) = 0 := by
  by_contra hne
  have key : ∀ e : Option (Experiment Θ), (PMF.pure e) (some (zrevE A)) ≠ 0 → some (zrevE A) = e := by
    intro e he
    rw [PMF.pure_apply] at he
    by_contra h'
    exact he (if_neg h')
  unfold nextD at hne
  split_ifs at hne
  all_goals first
    | exact absurd (key _ hne) (Option.some_ne_none _)
    | exact zrevE_ne_unifE E (Option.some.inj (key _ hne))
    | exact zrevE_ne_revE E (Option.some.inj (key _ hne))
    | exact zrevE_ne_ejE E (d.Jf h) (naiveBelief E h) (Option.some.inj (key _ hne))
    | (rcases mixRU_support hne with h1 | h1
       · exact zrevE_ne_revE E (Option.some.inj h1)
       · exact zrevE_ne_unifE E (Option.some.inj h1))
theorem prefDevs_unifs {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hr : Revealed h)
    (hc : chainOut (ejAt E d) h = none) :
    ∀ k, k ≤ certLen E d t h →
      prefDevs (sigD E d) t (h ++ List.replicate k unifP) = prefDevs (sigD E d) t h := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.replicate_succ', ← List.append_assoc,
      prefDevs_snoc _ _ _ (fun h0 => hne (List.append_eq_nil_iff.1 h0).1), if_neg, List.append_nil]
    · exact ih (by omega)
    · exact nextD_certStep E d hne hr hc (by omega)
variable [Nonempty A] (p : PMF ℕ)
theorem recvBelief_partialD (H : DomHyp E p d) {S : Hist Θ} (hns : ¬ Special d S)
    (hne : (recvInfo p S).Nonempty) (hτ : ∃ τ, p τ ≠ 0 ∧ S.length ≤ τ) (θ : Θ) :
    recvBelief (νD E p d) p S θ = if θ = thG E S then 1 else 0 := by
  classical
  obtain ⟨τ, hpτ, hSτ⟩ := hτ
  have hS : (St S).Nonempty := St_nonempty_of_recv hne
  set θg := thG E S with hθg
  have hθgS := (thG_spec E hS).1
  obtain ⟨x, g, rfl⟩ : ∃ x g, S = x :: g := by
    cases S with
    | nil => exact absurd (Or.inl (by simp)) hns
    | cons x g => exact ⟨x, g, rfl⟩
  have hg : g ≠ [] := by
    rintro rfl; exact hns (Or.inl (by simp))
  have hglen : 1 ≤ g.length := List.length_pos_iff.2 hg
  set zc := zcode A θg with hzc
  set h1 : Hist Θ := (x :: g) ++ [(zrevE A, zc)] with hh1
  have hh1ne : h1 ≠ [] := by simp [h1]
  have hθ1 : θg ∈ St h1 := by
    refine mem_St.2 fun y hy => ?_
    rw [hh1, List.mem_append] at hy
    rcases hy with hy | hy
    · exact mem_St.1 hθgS y hy
    · simp only [List.mem_singleton] at hy; subst hy; simp [zrevE, PMF.pure_apply, zc]
  have hr1 : Revealed h1 := revealed_of_zrevE E ⟨θg, hθ1⟩
  have hc1 : chainOut (ejAt E d) h1 = none := chainOut_snoc_zrevE E d _ _
  set cl := certLen E d τ h1 with hcl
  have hcl_le : cl ≤ τ + 1 - h1.length := certLen_le E d τ h1
  set hsQ : Hist Θ := h1 ++ List.replicate cl unifP with hhsQ
  have hsQ_eq : hsQ = x :: (g ++ ((zrevE A, zc) :: List.replicate cl unifP)) := by
    simp [hsQ, h1]
  have hlen1 : h1.length = g.length + 2 := by simp [h1]
  have hlenQ : hsQ.length = g.length + 2 + cl := by simp [hsQ, hlen1]
  have hθQ : θg ∈ St hsQ := by rw [hhsQ, St_unifs]; exact hθ1
  have hrQ : Revealed hsQ := revealed_unifs hr1 cl
  have hcQ : chainOut (ejAt E d) hsQ = none := by rw [hhsQ, chainOut_unifs']; exact hc1
  set Q : Play Θ := ⟨θg, τ, hsQ, Finset.Icc 1 g.length⟩ with hQdef
  have hQ : Q ∈ recvInfo p (x :: g) := by
    refine ⟨⟨hpτ, by simp [Q, hsQ, h1], ?_, mem_St.1 hθQ, ?_⟩, ?_⟩
    · show hsQ.length ≤ τ + 1
      have hS' : g.length + 1 ≤ τ := by simpa using hSτ
      rw [hlenQ]
      rw [hlen1] at hcl_le
      omega
    · intro i hi
      change i ∈ Finset.Icc 1 g.length at hi
      show i ∈ Finset.Icc 1 (hsQ.length - 1)
      rw [hlenQ]
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · show disclosed hsQ (Finset.Icc 1 g.length) = x :: g
      rw [hsQ_eq]; exact disclosed_Icc_append x g _
  have hpref : prefDevs (GD E d) τ hsQ =
      prefDevs (GD E d) τ (x :: g) ++ [((x :: g).length, SAct.exp (zrevE A) zc)] := by
    show prefDevs (sigD E d) τ (h1 ++ List.replicate cl unifP) = _
    rw [prefDevs_unifs d E hh1ne hr1 hc1 cl le_rfl, hh1,
      prefDevs_snoc _ _ _ (List.cons_ne_nil _ _), if_pos (show (sigD E d).next τ (x :: g) (some (zrevE A, zc).1) = 0 from nextD_zrevE d E τ _)]
  have hstop : stopDevs (GD E d) τ hsQ = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, h0⟩
    exact nextD_certStop E d hh1ne hr1 hc1 hl h0
  have hdisc0 : (GD E d).disclose τ hsQ (Finset.Icc 1 g.length) = 0 := by
    show discD E d τ hsQ (Finset.Icc 1 g.length) = 0
    unfold discD
    rw [if_neg (by omega), dif_neg, if_neg (fun h' => h'.2.2 hcQ), if_pos hrQ, PMF.pure_apply,
      if_neg]
    ·
      intro heq
      unfold revD at heq
      split_ifs at heq with hc hv hv2
      · have hm : g.length + 1 ∈ Finset.Icc 1 g.length := by
          rw [heq]; unfold allD; simp only [Finset.mem_Icc]; omega
        simp at hm
      · have hdis : disclosed hsQ (Finset.Icc 1 g.length) = x :: g := by
          rw [hsQ_eq]; exact disclosed_Icc_append x g _
        rw [heq, disclosed_certD d (by simp [hsQ, h1]) hc.1] at hdis
        have hhd : hd hsQ = x := by rw [hsQ_eq]; rfl
        rw [hhd] at hdis hc
        apply hns
        right; left
        refine ⟨hc.2, ?_⟩
        simp only [List.cons.injEq] at hdis
        show g = List.replicate (d.m x) unifP
        exact hdis.2.symm
      · have hm : g.length + 1 ∈ Finset.Icc 1 g.length := by
          rw [heq]; unfold allD; simp only [Finset.mem_Icc]; omega
        simp at hm
      · have hm : 1 ∈ Finset.Icc 1 g.length := by simp only [Finset.mem_Icc]; omega
        rw [heq] at hm; simp at hm
    · rintro ⟨x', s', h', -⟩
      have := congrArg List.length h'
      simp only [List.length_cons, List.length_nil] at this
      omega
  have hdevsQ : devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length) =
      prefDevs (GD E d) τ (x :: g) ++ [((x :: g).length, SAct.exp (zrevE A) zc)] ++
        [(hsQ.length, SAct.disc (Finset.Icc 1 g.length))] := by
    unfold devsQ discDevs
    rw [hpref, hstop, if_pos hdisc0, List.append_nil]
  have htotQ : tot (devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length)) = 1 := by
    rw [hdevsQ]
    unfold tot
    rw [Bnd.nDisc_append, Bnd.nDisc_append, nDisc_prefDevs', Bnd.nStop_append, Bnd.nStop_append,
      nStop_prefDevs']
    simp [Bnd.nDisc, Bnd.nStop, Bnd.isDisc, Bnd.isStop, List.filter_cons]
  have hdesQ : desTail (zrevE A) (devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length)) = some zc := by
    rw [hdevsQ]
    unfold desTail
    simp
  have hflQ : flD A τ (devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length)) = 0 := by
    unfold flD
    rw [if_neg]
    rintro ⟨hex, -, hz⟩
    unfold Bnd.exh at hex
    split_ifs at hex with hcond
    · obtain ⟨-, σ, o, hmem⟩ := hcond
      rw [hdevsQ] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hmem | hmem) | hmem
      · have := prefDevs_pos _ _ _ _ hmem
        simp only [List.length_cons] at this hSτ
        omega
      · simp only [Prod.mk.injEq, SAct.exp.injEq] at hmem
        obtain ⟨h1', rfl, -⟩ := hmem
        apply hz
        rw [hdevsQ, List.append_assoc, firstExp_append_none _ _ _ (firstExp_none _ _ fun e he => by
          have := prefDevs_pos _ _ _ e he; omega)]
        rw [h1']
        exact firstExp_cons_self _ _ _ _
      · simp at hmem
  set L := genLex E p (GD E d) (rankD E) with hL
  have hB : (recvInfo p (x :: g) ∩ feasibleSet p).Nonempty := ⟨Q, hQ, hQ.1⟩
  obtain ⟨P0, hP0, hP0k⟩ := L.key_mem _ hB
  refine InfraR.LexData.recvBelief_single L (x :: g) (L.key _ hB) ⟨P0, hP0.1, hP0k⟩
    (fun P hP => L.key_le _ hB ⟨hP, hP.1⟩) θg ?_ θ
  intro P hP hPk
  have hle : L.κ P ≤ L.κ Q := hPk ▸ L.key_le _ hB ⟨hQ, hQ.1⟩
  change keyD E P.t (devs (GD E d) P) ≤
    keyD E τ (devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length)) at hle
  have hPS : P.θ ∈ St (x :: g) := by
    rw [← hP.2]; exact St_disclosed P.hs P.D (mem_St.2 hP.1.2.2.2.1)
  have e1 : flD A P.t (devs (GD E d) P) = 0 := by
    have := keyD_le_fl E hle; omega
  have e2 : tot (devs (GD E d) P) = 1 := by
    have a := keyD_le_tot E hle (by rw [e1, hflQ])
    rcases Nat.lt_or_ge (tot (devs (GD E d) P)) 1 with h0 | h0
    · exact absurd (dominance d E p H hP (by omega) e1) hns
    · omega
  have e3 : dd (zrevE A) (devs (GD E d) P) = 0 := by
    have := keyD_le_dd E hle (by rw [e1, hflQ]) (by rw [e2, htotQ])
    unfold dd at this; rw [hdesQ] at this; simp at this
    unfold dd; rw [if_neg this]
  obtain ⟨o, ho⟩ := dd_zero (zrevE A) e3
  have hddQ : dd (zrevE A) (devsQ (GD E d) τ hsQ (Finset.Icc 1 g.length)) = 0 := by
    unfold dd; rw [hdesQ]; simp
  have h3 := keyD_le_cth E hle (by rw [e1, hflQ]) (by rw [e2, htotQ]) (by rw [e3, hddQ])
  rw [cth_of_desTail (zrevE A) (rkZ E) ho, cth_of_desTail (zrevE A) (rkZ E) hdesQ] at h3
  obtain ⟨k, hk⟩ := desTail_some (zrevE A) ho
  rw [devs_eq] at hk
  have hmem := exp_mem_devsQ hk
  have ho' : o = zcode A P.θ := by
    have := hP.1.2.2.2.1 _ hmem
    simp only [zrevE, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at this
    exact this
  rw [ho'] at h3
  unfold rkZ at h3
  rw [zdecode_zcode, hzc, zdecode_zcode] at h3
  have h4 := (thG_spec E hS).2 P.θ hPS
  exact uRank_inj E (le_antisymm h3 h4)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
theorem nU_single (x : Experiment Θ × ℕ) : nU [x] = 0 := by simp [nU]
theorem need_single (x : Experiment Θ × ℕ) : need d [x] = d.m x := by
  simp [need, nU_single]; rfl
theorem chainOut_single' (ej : Hist Θ → Experiment Θ) (x : Experiment Θ × ℕ) :
    chainOut ej [x] = none := by
  unfold chainOut
  simp only [List.reverse_singleton, chainR]
  split_ifs <;> simp_all [chainR]
theorem pure_some_ne {e : Experiment Θ} {e' : Option (Experiment Θ)}
    (h : (PMF.pure e') (some e) ≠ 0) : some e = e' := by
  rw [PMF.pure_apply] at h; by_contra h'; exact h (if_neg h')
theorem nextD_head {t : ℕ} {x : Experiment Θ × ℕ} {e : Experiment Θ} (ht : 1 ≤ t)
    (hnr : ¬ Revealed [x]) (he : nextD E d t [x] (some e) ≠ 0) :
    (¬ IsTop d t ∧ e = revE ∧ (d.m x = 0 ∨ t ≤ d.m x)) ∨ (IsTop d t ∧ e = ejAt E d [x] ∧ (d.m x = 0 ∨ t ≤ d.m x)) ∨
    (e = unifE ∧ 1 ≤ d.m x ∧ d.m x ≤ t ∧
      (IsTop d t → d.m x + 1 ≤ t ∨ LP.lpVal E (d.vL x) (naiveBelief E [x]) ≤ d.vH x)) := by
  have hneed := need_single d x
  have hm' : d.m (hd [x]) = d.m x := rfl
  have hv' : d.vH (hd [x]) = d.vH x := rfl
  have hl' : d.vL (hd [x]) = d.vL x := rfl
  have hc : chainOut (ejAt E d) [x] = none := chainOut_single' _ x
  have hl : ([x] : Hist Θ).length = 1 := rfl
  unfold nextD at he
  rw [if_neg (by rw [hl]; omega), if_neg (fun h => h.2 hc), if_neg hnr] at he
  split_ifs at he with h1 h2 h3 h4 h2 h3 h4 h5 h6
  · exact Or.inr (Or.inl ⟨h1, Option.some.inj (pure_some_ne he), Or.inl (by omega)⟩)
  · refine Or.inr (Or.inr ⟨Option.some.inj (pure_some_ne he), by omega, by omega, fun _ => ?_⟩)
    left; omega
  · refine Or.inr (Or.inr ⟨Option.some.inj (pure_some_ne he), by omega, by omega, fun _ => ?_⟩)
    right; rw [← hl', ← hv']; exact h4.2
  · exact Or.inr (Or.inl ⟨h1, Option.some.inj (pure_some_ne he), Or.inr (by omega)⟩)
  · exact Or.inl ⟨h1, Option.some.inj (pure_some_ne he), Or.inl (by omega)⟩
  · exact Or.inr (Or.inr ⟨Option.some.inj (pure_some_ne he), by omega, by omega,
      fun h => absurd h h1⟩)
  · rcases mixRU_support he with h7 | h7
    · exact Or.inl ⟨h1, Option.some.inj h7, Or.inr (by omega)⟩
    · exact Or.inr (Or.inr ⟨Option.some.inj h7, by omega, by omega, fun h => absurd h h1⟩)
  · exact absurd ⟨hl, by omega⟩ h5
  · exact absurd ⟨hl, by omega⟩ h5
  · exact Or.inl ⟨h1, Option.some.inj (pure_some_ne he), Or.inr (by omega)⟩
theorem nextD_head_none {t : ℕ} {x : Experiment Θ × ℕ} (ht : 1 ≤ t) (hnr : ¬ Revealed [x]) :
    nextD E d t [x] none = 0 := by
  have hc : chainOut (ejAt E d) [x] = none := chainOut_single' _ x
  have hl : ([x] : Hist Θ).length = 1 := rfl
  unfold nextD
  rw [if_neg (by rw [hl]; omega), if_neg (fun h => h.2 hc), if_neg hnr]
  split_ifs <;> simp [PMF.pure_apply, mixRU_none]
theorem nextD_chain {t : ℕ} {h : Hist Θ} (htop : IsTop d t) (hc : chainOut (ejAt E d) h ≠ none)
    (hl : h.length < t + 1) : nextD E d t h = PMF.pure (some unifE) := by
  unfold nextD
  rw [if_neg (by omega), if_pos ⟨htop, hc⟩]
theorem unifs_of_expDevsD {t : ℕ} {θ : Θ} (htop : IsTop d t) :
    ∀ (ys pre : Hist Θ), chainOut (ejAt E d) pre ≠ none →
      expDevs (sigD E d) t pre ys = [] → (∀ y ∈ ys, y.1 θ y.2 ≠ 0) →
      (pre ++ ys).length ≤ t + 1 → ys = List.replicate ys.length unifP := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro pre hc hdev hpos hlen
    simp only [expDevs, List.append_eq_nil_iff] at hdev
    obtain ⟨h1, h2⟩ := hdev
    have hlen' : pre.length < t + 1 := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have hy1 : y.1 = unifE := by
      by_contra hne
      have : (sigD E d).next t pre (some y.1) = 0 := by
        show nextD E d t pre (some y.1) = 0
        rw [nextD_chain d E htop hc hlen', PMF.pure_apply]
        rw [if_neg (fun h => hne (Option.some.inj h))]
      rw [if_pos this] at h1; simp at h1
    have hy2 : y.2 = 0 := by
      have := hpos y (by simp); rw [hy1] at this; exact unifE_ne this
    have hy : y = unifP := Prod.ext hy1 hy2
    subst hy
    have hc' : chainOut (ejAt E d) (pre ++ [unifP]) ≠ none := by
      unfold unifP; rw [chainOut_snoc_unif]; exact hc
    have := ih _ hc' h2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      (by simpa using hlen)
    rw [List.length_cons, List.replicate_succ, ← this]
theorem naiveBelief_unifs (h : Hist Θ) (k : ℕ) :
    naiveBelief E (h ++ List.replicate k unifP) = naiveBelief E h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, naiveBelief_snoc_unif, ih]
theorem imitVal_unifs {h : Hist Θ} (hne : h ≠ []) (k : ℕ) :
    imitVal E d (h ++ List.replicate k unifP) = imitVal E d h := by
  unfold imitVal; rw [naiveBelief_unifs, hd_append hne]
theorem not_revealed_unifs {h : Hist Θ} (hnr : ¬ Revealed h) (k : ℕ) :
    ¬ Revealed (h ++ List.replicate k unifP) := by
  rwa [Revealed, St_unifs]
theorem nextD_unifs [Nonempty A] {p : PMF ℕ} (H : DomHyp E p d) {t j : ℕ}
    {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x]) (hj1 : 1 ≤ j) (hjm : j < d.m x)
    (hmt : d.m x ≤ t)
    (htop : IsTop d t → d.m x + 1 ≤ t ∨ LP.lpVal E (d.vL x) (naiveBelief E [x]) ≤ d.vH x) :
    nextD E d t ([x] ++ List.replicate j unifP) = PMF.pure (some unifE) := by
  have hne : ([x] : Hist Θ) ≠ [] := by simp
  have hl : ([x] ++ List.replicate j unifP).length = j + 1 := by simp
  have hc : chainOut (ejAt E d) ([x] ++ List.replicate j unifP) = none := by
    rw [chainOut_unifs']; exact chainOut_single' _ x
  have hnu : nU ([x] ++ List.replicate j unifP) = j := by rw [nU_unifs hne, nU_single]; simp
  have hhd : hd ([x] ++ List.replicate j unifP) = x := hd_append hne _
  have hneed : need d ([x] ++ List.replicate j unifP) = d.m x - j := by
    unfold need; rw [hnu, hhd]
  have hnr' := not_revealed_unifs hnr j
  unfold nextD
  rw [if_neg (by omega), if_neg (fun h => h.2 hc), if_neg hnr']
  split_ifs with h1 h2 h3 h4 h2 h3 h4 h5 h6
  · omega
  · rfl
  · rfl
  · exfalso
    rcases htop h1 with h7 | h7
    · omega
    · apply h4
      refine ⟨by omega, ?_⟩
      rw [hhd, naiveBelief_unifs]; exact h7
  · omega
  · rfl
  · omega
  · rfl
  · exfalso
    apply h6
    rw [hhd, imitVal_unifs d E hne]
    exact H.hImit x (by omega)
  · omega
theorem nU_append_le {h : Hist Θ} (hne : h ≠ []) (l : Hist Θ) : nU h ≤ nU (h ++ l) := by
  cases h with
  | nil => exact absurd rfl hne
  | cons x r =>
    unfold nU
    simp only [List.cons_append, List.tail_cons, List.filter_append, List.length_append]
    omega
theorem Certified_append {h : Hist Θ} (hne : h ≠ []) (hc : Certified d h) (l : Hist Θ) :
    Certified d (h ++ l) := by
  unfold Certified at *
  rw [hd_append hne]
  exact hc.trans (nU_append_le hne l)
theorem certD_ne_empty {hs : Hist Θ} (hne : hs ≠ []) (hc : Certified d hs) (hm : 1 ≤ d.m (hd hs)) :
    certD d hs ≠ ∅ := by
  intro h0
  have h1 := disclosed_certD d hne hc
  rw [h0] at h1
  cases hs with
  | nil => exact hne rfl
  | cons x r =>
    have h2 : disclosed (x :: r) ∅ = [x] := by simp [disclosed]
    rw [h2] at h1
    have := congrArg List.length h1
    simp at this; omega
theorem allD_ne_empty {hs : Hist Θ} (hl : 2 ≤ hs.length) : allD hs ≠ ∅ := by
  intro h0
  have : 1 ∈ allD hs := by unfold allD; simp only [Finset.mem_Icc]; omega
  rw [h0] at this; simp at this
theorem RtD_cert {hs : Hist Θ} (hne : hs ≠ []) (hc : Certified d hs) (hm : 1 ≤ d.m (hd hs)) :
    RtD E d (disclosed hs (certD d hs)) = d.vH (hd hs) := by
  rw [disclosed_certD d hne hc]
  unfold RtD
  rw [if_neg (by simp; omega), if_pos ⟨hm, rfl⟩]
  rfl
theorem RtD_empty {hs : Hist Θ} (hne : hs ≠ []) : RtD E d (disclosed hs ∅) = d.vL (hd hs) := by
  cases hs with
  | nil => exact absurd rfl hne
  | cons x r =>
    have h2 : disclosed (x :: r) ∅ = [x] := by simp [disclosed]
    rw [h2]
    unfold RtD
    rw [if_pos (by simp)]
    rfl
theorem discD_certified [Nonempty A] {p : PMF ℕ} (H : DomHyp E p d) {t : ℕ} {hs : Hist Θ}
    (hl : 2 ≤ hs.length) (hc : Certified d hs) (hm : 1 ≤ d.m (hd hs))
    (hnot : ¬ ∃ x s, hs = [x, (revE, s)]) : discD E d t hs ∅ = 0 := by
  classical
  have hne : hs ≠ [] := by rintro rfl; simp at hl
  have hcne := certD_ne_empty d hne hc hm
  have hane := allD_ne_empty hl
  have key : ∀ D : Finset ℕ, D ≠ ∅ → (PMF.pure D) ∅ = 0 := by
    intro D hD; rw [PMF.pure_apply, if_neg (fun h => hD h.symm)]
  unfold discD
  rw [if_neg (by omega), dif_neg (fun ⟨x, s, h, _⟩ => hnot ⟨x, s, h⟩)]
  split_ifs with h1 h2
  · apply key
    unfold chainD
    split_ifs with h3 h4 h5
    · exact hcne
    · exact absurd ⟨hc, hm⟩ h4
    · exact hcne
    · exact hane
  · apply key
    unfold revD
    rw [if_pos ⟨hc, hm⟩]
    split_ifs
    · exact hane
    · exact hcne
  · apply key
    unfold argD
    split_ifs with h3 h4
    · exact hcne
    · exfalso
      apply h3
      refine ⟨hc, fun D hD => (h4 D hD).trans ?_⟩
      rw [RtD_empty d E hne, RtD_cert d E hne hc hm]
      exact H.hVH _ hm
    · intro h0
      have hmax := (Classical.choose_spec ((allD hs).powerset.exists_max_image
        (fun D => RtD E d (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2
      rw [h0] at hmax
      exact h4 hmax
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
noncomputable def cHD (t : ℕ) (x : Experiment Θ × ℕ) : Hist Θ :=
  [x, (ejAt E d [x], ocode Θ (none : Option A))] ++ List.replicate (t - 1) unifP
theorem cHD_length {t : ℕ} (ht : 1 ≤ t) (x : Experiment Θ × ℕ) : (cHD d E t x).length = t + 1 := by
  simp [cHD]; omega
include E in
theorem nU_rev (x : Experiment Θ × ℕ) (c : ℕ) : nU [x, ((revE : Experiment Θ), c)] = 0 := by
  have : ((revE : Experiment Θ), c) ≠ unifP := fun h => unifE_ne_revE E (congrArg Prod.fst h).symm
  simp [nU, this]
variable [Nonempty A] {p : PMF ℕ}
theorem unif_path (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ}
    (hnr : ¬ Revealed [x]) (hmt : d.m x ≤ t)
    (htop : IsTop d t → d.m x + 1 ≤ t ∨ LP.lpVal E (d.vL x) (naiveBelief E [x]) ≤ d.vH x) :
    ∀ (r : Hist Θ) (j : ℕ), 1 ≤ j →
      expDevs (sigD E d) t ([x] ++ List.replicate j unifP) r = [] → (∀ y ∈ r, y.1 θ y.2 ≠ 0) →
      Certified d ([x] ++ List.replicate j unifP ++ r) ∨
        (r = List.replicate r.length unifP ∧ j + r.length < d.m x) := by
  have hne : ([x] : Hist Θ) ≠ [] := by simp
  have hcert : ∀ j, d.m x ≤ j → ∀ r : Hist Θ, Certified d ([x] ++ List.replicate j unifP ++ r) := by
    intro j hj r
    refine Certified_append d (by simp) ?_ r
    unfold Certified
    rw [hd_append hne, nU_unifs hne, nU_single]
    exact le_trans hj (by simp)
  intro r
  induction r with
  | nil =>
    intro j hj _ _
    by_cases hmj : d.m x ≤ j
    · exact Or.inl (hcert j hmj [])
    · exact Or.inr ⟨rfl, by simp; omega⟩
  | cons y r ih =>
    intro j hj hdev hpos
    by_cases hmj : d.m x ≤ j
    · exact Or.inl (hcert j hmj _)
    simp only [expDevs, List.append_eq_nil_iff] at hdev
    obtain ⟨h1, h2⟩ := hdev
    have hnext := nextD_unifs d E H hnr hj (by omega) hmt htop
    have hy1 : y.1 = unifE := by
      by_contra hne'
      have : (sigD E d).next t ([x] ++ List.replicate j unifP) (some y.1) = 0 := by
        show nextD E d t _ (some y.1) = 0
        rw [hnext, PMF.pure_apply, if_neg (fun h => hne' (Option.some.inj h))]
      rw [if_pos this] at h1; simp at h1
    have hy2 : y.2 = 0 := by
      have := hpos y (by simp); rw [hy1] at this; exact unifE_ne this
    have hy : y = unifP := Prod.ext hy1 hy2
    subst hy
    have hrep : [x] ++ List.replicate j unifP ++ [unifP] = [x] ++ List.replicate (j + 1) unifP := by
      rw [List.replicate_succ', List.append_assoc]
    rw [hrep] at h2
    rcases ih (j + 1) (by omega) h2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) with h | ⟨h, h'⟩
    · left
      have : [x] ++ List.replicate j unifP ++ unifP :: r = [x] ++ List.replicate (j + 1) unifP ++ r := by
        rw [← hrep]; simp
      rw [this]; exact h
    · right
      refine ⟨?_, by simp; omega⟩
      rw [List.length_cons, List.replicate_succ, ← h]
theorem devs_split {I a b c : Sig Θ} (h : I ++ a ++ b ++ c = I ++ []) : a = [] ∧ b = [] ∧ c = [] := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hl
  exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega),
    List.length_eq_zero_iff.1 (by omega)⟩
theorem classify_headD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    {θ : Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} (hF : Feas0 p t hs D)
    (hdis : disclosed hs D = [x])
    (hdev : devsQ (sigD E d) t hs D = prefDevs (sigD E d) t [x])
    (hpos : ∀ y ∈ hs, y.1 θ y.2 ≠ 0) :
    (t = 0 ∧ hs = [x] ∧ D = ∅) ∨ (1 ≤ t ∧ ¬ IsTop d t ∧ hs = [x, (revE, code θ)] ∧ D = ∅) ∨
      (1 ≤ t ∧ IsTop d t ∧ hs = cHD d E t x ∧ D = ∅) := by
  classical
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hF.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x := by simp only [disclosed, List.cons.injEq] at hdis; exact hdis.1
  subst hy
  set G := sigD E d with hG
  have hD0 : D = ∅ := D_empty_of_disclosed hdis (by simpa using hF.2.2.2)
  subst hD0
  have hsplit : (if G.init y.1 = 0 then [(0, SAct.exp y.1 y.2)] else []) ++ expDevs G t [y] r ++
      stopDevs G t (y :: r) ++ discDevs G t (y :: r) ∅ =
      (if G.init y.1 = 0 then [(0, SAct.exp y.1 y.2)] else []) ++ [] := by
    have := hdev
    simp only [devsQ, prefDevs, expDevs] at this
    exact this
  obtain ⟨hexp, hst, hdd⟩ := devs_split hsplit
  have hdisc : G.disclose t (y :: r) ∅ ≠ 0 := by
    intro h0; simp only [discDevs] at hdd; rw [if_pos h0] at hdd; simp at hdd
  have hlen := hF.2.2.1
  cases r with
  | nil =>
    by_cases ht : t = 0
    · exact Or.inl ⟨ht, rfl, rfl⟩
    · exfalso
      simp only [stopDevs, List.length_singleton] at hst
      rw [if_pos ⟨by omega, nextD_head_none d E (by omega) hnr⟩] at hst
      simp at hst
  | cons z r' =>
    simp only [List.length_cons] at hlen
    have ht : 1 ≤ t := by omega
    simp only [expDevs, List.append_eq_nil_iff] at hexp
    obtain ⟨hz, hr'⟩ := hexp
    have hznext : G.next t [y] (some z.1) ≠ 0 := by
      intro h0; rw [if_pos h0] at hz; simp at hz
    have hθy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
    rcases nextD_head d E ht hnr hznext with ⟨hnt, hz1, hm⟩ | ⟨htop, hz1, -⟩ | ⟨hz1, hm1, hmt, htc⟩
    ·
      have hz2 : z.2 = code θ := by
        have := hpos z (by simp); rw [hz1] at this; exact revE_ne this
      have hzeq : z = (revE, code θ) := Prod.ext hz1 hz2
      subst hzeq
      have hr'0 : r' = [] := by
        cases r' with
        | nil => rfl
        | cons w r'' =>
          exfalso
          simp only [List.length_cons] at hlen
          simp only [List.singleton_append, expDevs, List.append_eq_nil_iff] at hr'
          have : G.next t [y, (revE, code θ)] (some w.1) = 0 := by
            show nextD E d t [y, (revE, code θ)] (some w.1) = 0
            unfold nextD
            rw [if_neg (by simp; omega), if_neg (fun h => hnt h.1),
              if_pos (revealed_rev hθy), if_neg]
            · simp [PMF.pure_apply]
            · rintro ⟨h1, h2, -⟩
              unfold need at h1 h2
              rw [nU_rev E y (code θ)] at h1 h2
              have : d.m (hd [y, (revE, code θ)]) = d.m y := rfl
              simp only [List.length_cons, List.length_nil] at h2
              omega
          have h1 := hr'.1
          rw [if_pos this] at h1; simp at h1
      subst hr'0
      exact Or.inr (Or.inl ⟨ht, hnt, rfl, rfl⟩)
    ·
      obtain ⟨o, ho⟩ : ∃ o : Option A, z.2 = ocode Θ o := by
        have := hpos z (by simp); rw [hz1] at this; exact ejAt_support E d.Jf this
      have hzeq : z = (ejAt E d [y], ocode Θ o) := Prod.ext hz1 ho
      subst hzeq
      have hc2 : chainOut (ejAt E d) ([y] ++ [(ejAt E d [y], ocode Θ o)]) = some (ocode Θ o) :=
        chainOut_snoc_ej (ejAt E d) [y] (by simp) _
          (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
      have hunif := unifs_of_expDevsD d E (θ := θ) htop r' _ (by rw [hc2]; simp) hr'
        (fun w hw => hpos w (by simp [hw])) (by simp; omega)
      have hhs : y :: (ejAt E d [y], ocode Θ o) :: r' =
          ([y] ++ [(ejAt E d [y], ocode Θ o)]) ++ List.replicate r'.length unifP := by
        rw [← hunif]; rfl
      have hco : chainOut (ejAt E d) (y :: (ejAt E d [y], ocode Θ o) :: r') = some (ocode Θ o) := by
        rw [hhs, chainOut_unifs', hc2]
      have hfull : r'.length = t - 1 := by
        by_contra hne
        simp only [stopDevs] at hst
        rw [if_pos] at hst
        · simp at hst
        · refine ⟨by simp; omega, ?_⟩
          show nextD E d t _ none = 0
          rw [nextD_chain d E htop (by rw [hco]; simp) (by simp; omega)]
          simp [PMF.pure_apply]
      have ho' : o = none := by
        by_contra hon
        apply hdisc
        show discD E d t _ ∅ = 0
        unfold discD
        rw [if_neg (by simp), dif_neg, if_pos ⟨htop, by simp; omega, by rw [hco]; simp⟩]
        · rw [PMF.pure_apply, if_neg]
          intro h0
          unfold chainD at h0
          rw [hco] at h0
          simp only [Option.getD_some, odecode_ocode] at h0
          rw [if_neg hon] at h0
          split_ifs at h0 with h5
          · exact certD_ne_empty d (by simp) h5.1 h5.2.1 h0.symm
          · exact allD_ne_empty (by simp) h0.symm
        · rintro ⟨x', s', h', -⟩
          simp only [List.cons.injEq] at h'
          obtain ⟨-, h2, -⟩ := h'
          exact ejE_ne_revE E _ _ (congrArg Prod.fst h2)
      subst ho'
      refine Or.inr (Or.inr ⟨ht, htop, ?_, rfl⟩)
      rw [hhs, hfull]; rfl
    ·
      exfalso
      have hz2 : z.2 = 0 := by
        have := hpos z (by simp); rw [hz1] at this; exact unifE_ne this
      have hzeq : z = unifP := Prod.ext hz1 hz2
      subst hzeq
      have hr'' : expDevs G t ([y] ++ List.replicate 1 unifP) r' = [] := hr'
      rcases unif_path d E H hnr hmt htc r' 1 le_rfl hr'' (fun w hw => hpos w (by simp [hw]))
        with hc | ⟨hrep, hlt⟩
      · apply hdisc
        have heq : y :: unifP :: r' = [y] ++ List.replicate 1 unifP ++ r' := rfl
        show discD E d t _ ∅ = 0
        rw [heq]
        refine discD_certified d E H (by simp) hc (by rw [hd_append (by simp)]; exact hm1) ?_
        rintro ⟨x', s', h'⟩
        simp only [List.singleton_append, List.replicate_one, List.cons_append, List.nil_append,
          List.cons.injEq] at h'
        exact unifE_ne_revE E (congrArg Prod.fst h'.2.1)
      · have heq : y :: unifP :: r' = [y] ++ List.replicate (1 + r'.length) unifP := by
          conv_lhs => rw [hrep]
          simp [List.replicate_add]
        simp only [stopDevs] at hst
        rw [if_pos] at hst
        · simp at hst
        · refine ⟨by simp; omega, ?_⟩
          show nextD E d t _ none = 0
          rw [heq, nextD_unifs d E H hnr (by omega) hlt hmt htc]
          simp [PMF.pure_apply]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
theorem prefDevs_single (G : SenderStrategy Θ) (t : ℕ) (x : Experiment Θ × ℕ) :
    prefDevs G t [x] = prefDevs G 0 [x] := by
  simp [prefDevs, expDevs]
theorem prefDevs_single_pos (G : SenderStrategy Θ) (t : ℕ) (x : Experiment Θ × ℕ) :
    ∀ e ∈ prefDevs G t [x], e.1 = 0 := by
  intro e he
  simp only [prefDevs, expDevs, List.append_nil] at he
  split_ifs at he <;> simp_all
theorem prefDevs_cons (G : SenderStrategy Θ) (t : ℕ) (x : Experiment Θ × ℕ) (r : Hist Θ) :
    prefDevs G t (x :: r) = prefDevs G t [x] ++ expDevs G t [x] r := by
  simp [prefDevs, expDevs]
theorem init_forced_head (t : ℕ) (x : Experiment Θ × ℕ) :
    (forced (sigD E d) (prefDevs (sigD E d) t [x])).init x.1 = 1 := by
  by_cases h : (sigD E d).init x.1 = 0
  · have h1 : prefDevs (sigD E d) t [x] = [(0, SAct.exp x.1 x.2)] := by
      simp [prefDevs, expDevs, h]
    rw [h1, forced_init_exp _ _ x.1 x.2 (by simp) (by simp)]
    simp [PMF.pure_apply]
  · have h0 : prefDevs (sigD E d) t [x] = [] := by simp [prefDevs, expDevs, h]
    rw [h0, forced_init_of _ _ (by simp)]
    have hx : x.1 = d.σ0 := by
      by_contra hne
      apply h
      show (PMF.pure d.σ0) x.1 = 0
      rw [PMF.pure_apply, if_neg hne]
    show (PMF.pure d.σ0) x.1 = 1
    rw [hx]; simp [PMF.pure_apply]
theorem Fd_headD {t : ℕ} {x : Experiment Θ × ℕ} {r : Hist Θ} {D : Finset ℕ}
    (hdev : devsQ (sigD E d) t (x :: r) D = prefDevs (sigD E d) t [x]) :
    Fd (sigD E d) t (x :: r) D = stratStep (sigD E d) t [x] r *
      (if (x :: r).length ≤ t then nextD E d t (x :: r) none else 1) * discD E d t (x :: r) D := by
  have hs0 := prefDevs_single_pos (sigD E d) t x
  rw [Fd, hdev]
  simp only [stratF, stratPath]
  rw [init_forced_head d E t x, one_mul, stratStep_forced0 _ _ hs0 t r [x] (by simp),
    next_forced0 _ _ hs0 _ _ (by simp), disc_forced0 _ _ hs0 _ _ (by simp)]
  rfl
theorem expDevs_of_head {t : ℕ} {x : Experiment Θ × ℕ} {r : Hist Θ} {D : Finset ℕ}
    (hdev : devsQ (sigD E d) t (x :: r) D = prefDevs (sigD E d) t [x]) :
    expDevs (sigD E d) t [x] r = [] ∧ stopDevs (sigD E d) t (x :: r) = [] ∧
      discDevs (sigD E d) t (x :: r) D = [] := by
  have h := hdev
  unfold devsQ at h
  rw [prefDevs_cons] at h
  exact devs_split (h.trans (List.append_nil _).symm)
theorem discD_rev {t : ℕ} (ht : ¬ IsTop d t) (x : Experiment Θ × ℕ) (s : ℕ) :
    discD E d t [x, (revE, s)] = mixD (d.cL x (decode E s)) := by
  unfold discD
  have hm : ∃ x' s', [x, (revE, s)] = [x', (revE, s')] ∧ ¬ IsTop d t := ⟨x, s, rfl, ht⟩
  rw [if_neg (by simp), dif_pos hm]
  have h := (Classical.choose_spec (Classical.choose_spec hm)).1
  revert h
  generalize Classical.choose (Classical.choose_spec hm) = b
  generalize Classical.choose hm = a
  intro h
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  rw [← h.1, ← h.2]
theorem nextD_after_rev {t : ℕ} (ht : ¬ IsTop d t) {x : Experiment Θ × ℕ} {θ : Θ}
    (hθ : x.1 θ x.2 ≠ 0) (hl : 2 < t + 1) (hm : d.m x = 0 ∨ t ≤ d.m x) :
    nextD E d t [x, (revE, code θ)] = PMF.pure none := by
  unfold nextD
  rw [if_neg (by simp; omega), if_neg (fun h => ht h.1), if_pos (revealed_rev hθ), if_neg]
  rintro ⟨h1, h2, -⟩
  unfold need at h1 h2
  rw [nU_rev E x (code θ)] at h1 h2
  have : d.m (hd [x, (revE, code θ)]) = d.m x := rfl
  simp only [List.length_cons, List.length_nil] at h2
  omega
theorem nextD_head_rev_cond {t : ℕ} {x : Experiment Θ × ℕ} (ht1 : 1 ≤ t) (hnr : ¬ Revealed [x])
    (ht : ¬ IsTop d t) (he : nextD E d t [x] (some revE) ≠ 0) : d.m x = 0 ∨ t ≤ d.m x := by
  rcases nextD_head d E ht1 hnr he with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ht
  · exact absurd h.symm (unifE_ne_revE E)
theorem nextD_head_ej_cond {t : ℕ} {x : Experiment Θ × ℕ} (ht1 : 1 ≤ t) (hnr : ¬ Revealed [x])
    (he : nextD E d t [x] (some (ejAt E d [x])) ≠ 0) : d.m x = 0 ∨ t ≤ d.m x := by
  rcases nextD_head d E ht1 hnr he with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
  · exact absurd h (ejE_ne_revE E _ _)
  · exact h
  · exact absurd h (ejE_ne_unifE E _ _)
theorem devsQ_head0D (x : Experiment Θ × ℕ) :
    devsQ (sigD E d) 0 [x] ∅ = prefDevs (sigD E d) 0 [x] := by
  have h1 := disc_single_one' _ (sigD_wf E d) 0 x
  simp only [devsQ, stopDevs, discDevs, h1]
  simp
theorem Fd_head0D (x : Experiment Θ × ℕ) : Fd (sigD E d) 0 [x] ∅ = 1 := by
  rw [Fd_headD d E (devsQ_head0D d E x)]
  have h1 := disc_single_one' _ (sigD_wf E d) 0 x
  change _ * _ * (sigD E d).disclose 0 [x] ∅ = 1
  rw [h1]
  simp [stratStep]
theorem devsQ_revD {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ} (ht1 : 1 ≤ t) (hnr : ¬ Revealed [x])
    (ht : ¬ IsTop d t) (hθ : x.1 θ x.2 ≠ 0) (he : nextD E d t [x] (some revE) ≠ 0)
    (hc0 : 0 < d.cL x θ) (hc1 : d.cL x θ ≤ 1) :
    devsQ (sigD E d) t [x, (revE, code θ)] ∅ = prefDevs (sigD E d) t [x] := by
  have hcond := nextD_head_rev_cond d E ht1 hnr ht he
  have hpre : prefDevs (sigD E d) t [x, (revE, code θ)] = prefDevs (sigD E d) t [x] := by
    rw [show ([x, (revE, code θ)] : Hist Θ) = [x] ++ [(revE, code θ)] from rfl,
      prefDevs_snoc _ _ _ (by simp),
      if_neg (show (sigD E d).next t [x] (some (revE, code θ).1) ≠ 0 from he), List.append_nil]
  have hst : stopDevs (sigD E d) t [x, (revE, code θ)] = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, h0⟩
    change nextD E d t _ none = 0 at h0
    simp only [List.length_cons, List.length_nil] at hl
    rw [nextD_after_rev d E ht hθ (by omega) hcond] at h0
    simp [PMF.pure_apply] at h0
  have hdc : discDevs (sigD E d) t [x, (revE, code θ)] ∅ = [] := by
    unfold discDevs
    rw [if_neg]
    change discD E d t _ ∅ ≠ 0
    rw [discD_rev d E ht, decode_code, mixD_empty hc0.le hc1]
    simpa using hc0
  unfold devsQ
  rw [hpre, hst, hdc]
  simp
theorem Fd_revD {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ} (ht1 : 1 ≤ t) (hnr : ¬ Revealed [x])
    (ht : ¬ IsTop d t) (hθ : x.1 θ x.2 ≠ 0) (he : nextD E d t [x] (some revE) ≠ 0)
    (hc0 : 0 < d.cL x θ) (hc1 : d.cL x θ ≤ 1) :
    Fd (sigD E d) t [x, (revE, code θ)] ∅ =
      nextD E d t [x] (some revE) * ENNReal.ofReal (d.cL x θ) := by
  have hcond := nextD_head_rev_cond d E ht1 hnr ht he
  have h2 : (if ([x, (revE, code θ)] : Hist Θ).length ≤ t then
      nextD E d t [x, (revE, code θ)] none else 1) = 1 := by
    split_ifs with hl
    · simp only [List.length_cons, List.length_nil] at hl
      rw [nextD_after_rev d E ht hθ (by omega) hcond]
      simp [PMF.pure_apply]
    · rfl
  rw [Fd_headD d E (devsQ_revD d E ht1 hnr ht hθ he hc0 hc1), h2, discD_rev d E ht, decode_code,
    mixD_empty hc0.le hc1]
  simp only [stratStep, mul_one]
  rfl
theorem stratStep_unifsD {t : ℕ} (htop : IsTop d t) :
    ∀ (k : ℕ) (pre : Hist Θ), chainOut (ejAt E d) pre ≠ none → pre.length + k ≤ t + 1 →
      stratStep (sigD E d) t pre (List.replicate k unifP) = 1 ∧
        expDevs (sigD E d) t pre (List.replicate k unifP) = [] := by
  intro k
  induction k with
  | zero => intros; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro pre hc hl
    have hn : (sigD E d).next t pre = PMF.pure (some unifE) :=
      nextD_chain d E htop hc (by omega)
    have hc' : chainOut (ejAt E d) (pre ++ [unifP]) ≠ none := by
      unfold unifP; rw [chainOut_snoc_unif]; exact hc
    obtain ⟨h1, h2⟩ := ih (pre ++ [unifP]) hc' (by simp; omega)
    rw [List.replicate_succ]
    simp only [stratStep, expDevs, h1, h2, hn]
    refine ⟨by simp [unifP, PMF.pure_apply], ?_⟩
    rw [if_neg (by simp [unifP, PMF.pure_apply])]
    rfl
theorem chainOut_cHD (t : ℕ) (x : Experiment Θ × ℕ) :
    chainOut (ejAt E d) (cHD d E t x) = some (ocode Θ (none : Option A)) := by
  unfold cHD
  rw [chainOut_unifs']
  exact chainOut_snoc_ej (ejAt E d) [x] (by simp) _
    (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
theorem nU_cHD (t : ℕ) (x : Experiment Θ × ℕ) : nU (cHD d E t x) = t - 1 := by
  unfold cHD
  rw [nU_unifs (by simp)]
  have : (ejAt E d [x], ocode Θ (none : Option A)) ≠ unifP :=
    fun h => ejE_ne_unifE E _ _ (congrArg Prod.fst h)
  simp [nU, this]
theorem discD_cHD {t : ℕ} (htop : IsTop d t) (ht1 : 1 ≤ t) {x : Experiment Θ × ℕ}
    (hm : d.m x = 0 ∨ t ≤ d.m x) : discD E d t (cHD d E t x) = PMF.pure ∅ := by
  have hco := chainOut_cHD d E t x
  have hl := cHD_length d E ht1 x
  unfold discD
  rw [if_neg (by omega), dif_neg (fun ⟨_, _, _, h⟩ => h htop),
    if_pos ⟨htop, hl, by rw [hco]; simp⟩]
  congr 1
  unfold chainD
  rw [hco]
  simp only [Option.getD_some, odecode_ocode]
  rw [if_pos trivial, if_neg]
  rintro ⟨hc, hm1⟩
  unfold Certified at hc
  rw [nU_cHD] at hc
  have : hd (cHD d E t x) = x := rfl
  rw [this] at hc hm1
  omega
theorem devsQ_topD {t : ℕ} {x : Experiment Θ × ℕ} (htop : IsTop d t) (ht1 : 1 ≤ t)
    (hnr : ¬ Revealed [x]) (he : nextD E d t [x] (some (ejAt E d [x])) ≠ 0) :
    devsQ (sigD E d) t (cHD d E t x) ∅ = prefDevs (sigD E d) t [x] := by
  have hm := nextD_head_ej_cond d E ht1 hnr he
  have hc2 : chainOut (ejAt E d) [x, (ejAt E d [x], ocode Θ (none : Option A))] ≠ none := by
    rw [show ([x, (ejAt E d [x], ocode Θ (none : Option A))] : Hist Θ) =
      [x] ++ [(ejAt E d [x], ocode Θ (none : Option A))] from rfl,
      chainOut_snoc_ej (ejAt E d) [x] (by simp) _
        (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))]
    simp
  have hu := (stratStep_unifsD d E htop (t - 1) _ hc2 (by simp; omega)).2
  have hpre : prefDevs (sigD E d) t (cHD d E t x) = prefDevs (sigD E d) t [x] := by
    unfold cHD
    rw [List.cons_append, prefDevs_cons]
    simp only [List.cons_append, List.nil_append, expDevs]
    rw [if_neg (show (sigD E d).next t [x] (some (ejAt E d [x], ocode Θ (none : Option A)).1) ≠ 0
      from he)]
    simp only [List.nil_append, List.singleton_append]
    rw [hu, List.append_nil]
  have hst : stopDevs (sigD E d) t (cHD d E t x) = [] := by
    unfold stopDevs; rw [if_neg]; rintro ⟨hl, -⟩; rw [cHD_length d E ht1] at hl; omega
  have hdc : discDevs (sigD E d) t (cHD d E t x) ∅ = [] := by
    unfold discDevs; rw [if_neg]
    change discD E d t _ ∅ ≠ 0
    rw [discD_cHD d E htop ht1 hm]; simp [PMF.pure_apply]
  unfold devsQ
  rw [hpre, hst, hdc]
  simp
theorem Fd_topD {t : ℕ} {x : Experiment Θ × ℕ} (htop : IsTop d t) (ht1 : 1 ≤ t)
    (hnr : ¬ Revealed [x]) (he : nextD E d t [x] (some (ejAt E d [x])) ≠ 0) :
    Fd (sigD E d) t (cHD d E t x) ∅ = nextD E d t [x] (some (ejAt E d [x])) := by
  have hm := nextD_head_ej_cond d E ht1 hnr he
  have hc2 : chainOut (ejAt E d) [x, (ejAt E d [x], ocode Θ (none : Option A))] ≠ none := by
    rw [show ([x, (ejAt E d [x], ocode Θ (none : Option A))] : Hist Θ) =
      [x] ++ [(ejAt E d [x], ocode Θ (none : Option A))] from rfl,
      chainOut_snoc_ej (ejAt E d) [x] (by simp) _
        (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))]
    simp
  have hu := (stratStep_unifsD d E htop (t - 1) _ hc2 (by simp; omega)).1
  have hdev := devsQ_topD d E htop ht1 hnr he
  unfold cHD at hdev ⊢
  rw [List.cons_append] at hdev ⊢
  rw [Fd_headD d E hdev, if_neg (by simp; omega)]
  rw [← List.cons_append, ← cHD, discD_cHD d E htop ht1 hm]
  simp only [List.cons_append, List.nil_append, stratStep]
  rw [hu]
  simp [PMF.pure_apply]
  rfl
theorem lik_cHD (θ : Θ) (t : ℕ) (x : Experiment Θ × ℕ) :
    lik θ (cHD d E t x) = lik θ [x] * ejAt E d [x] θ (ocode Θ (none : Option A)) := by
  unfold cHD
  simp [lik, List.map_append, List.prod_append, unifP, unifE, PMF.pure_apply]
theorem lik_rev (θ : Θ) (x : Experiment Θ × ℕ) :
    lik θ [x, (revE, code θ)] = lik θ [x] := by
  simp [lik, revE, PMF.pure_apply]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
open Classical in
noncomputable def revW (x : Experiment Θ × ℕ) : ENNReal :=
  ∑' t, if t = 0 ∨ IsTop d t then 0 else p t * nextD E d t [x] (some revE)
open Classical in
noncomputable def topW (x : Experiment Θ × ℕ) : ENNReal :=
  ∑' t, if t = 0 ∨ ¬ IsTop d t then 0 else p t * nextD E d t [x] (some (ejAt E d [x]))
noncomputable def WHD (x : Experiment Θ × ℕ) (θ : Θ) : ENNReal :=
  lik θ [x] * (p 0 + revW d E p x * ENNReal.ofReal (d.cL x θ) +
    topW d E p x * ejAt E d [x] θ (ocode Θ (none : Option A)))
open Classical in
theorem tsum_headD (x : Experiment Θ × ℕ) (L c e : ENNReal) :
    ∑' t, (if t = 0 then p 0 * L else if IsTop d t then
        p t * L * (nextD E d t [x] (some (ejAt E d [x])) * e)
      else p t * L * (nextD E d t [x] (some revE) * c)) =
      L * (p 0 + revW d E p x * c + topW d E p x * e) := by
  classical
  have hpt : ∀ t, (if t = 0 then p 0 * L else if IsTop d t then
        p t * L * (nextD E d t [x] (some (ejAt E d [x])) * e)
      else p t * L * (nextD E d t [x] (some revE) * c)) =
      L * ((if t = 0 then p 0 else 0) +
        (if t = 0 ∨ IsTop d t then 0 else p t * nextD E d t [x] (some revE)) * c +
        (if t = 0 ∨ ¬ IsTop d t then 0 else p t * nextD E d t [x] (some (ejAt E d [x]))) * e) := by
    intro t
    by_cases h0 : t = 0
    · subst h0; simp
      ring
    · by_cases h1 : IsTop d t
      · simp [h0, h1]; ring
      · simp [h0, h1]; ring
  rw [tsum_congr hpt, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq,
    ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, revW, topW]
theorem S_headD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1) (θ : Θ) :
    (genLex E p (GD E d) (rankD E)).S
      (recvInfo p [x] ∩ {P | P.θ = θ} ∩ (genLex E p (GD E d) (rankD E)).cls
        ((rankD E).κ' 0 (prefDevs (GD E d) 0 [x]))) =
      E.prior θ * WHD d E p x θ := by
  classical
  set G := GD E d with hG
  set R := rankD E with hR
  rw [genLex_S_theta E p _ R (recvInfo p [x])
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  set Z := {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = [x]} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' 0 (prefDevs G 0 [x])} with hZ
  by_cases hθ : x.1 θ x.2 = 0
  · have hL : lik θ [x] = 0 := by simp [lik, hθ]
    rw [WHD, hL, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    by_cases hq : q ∈ Z
    · rw [Set.indicator_of_mem hq]
      obtain ⟨y, r, hy⟩ : ∃ y r, q.2.1 = y :: r := by
        cases hh : q.2.1 with
        | nil => exact absurd hh hq.2.1.2.1
        | cons y r => exact ⟨y, r, rfl⟩
      have hd := hq.1.2
      rw [hy] at hd
      simp only [disclosed, List.cons.injEq] at hd
      rw [hy, hd.1]; simp [lik, hθ]
    · exact Set.indicator_of_notMem hq _
  let i : ℕ → ℕ × Hist Θ × Finset ℕ := fun t =>
    if t = 0 then (0, [x], ∅) else if IsTop d t then (t, cHD d E t x, ∅)
    else (t, [x, (revE, code θ)], ∅)
  have hi1 : ∀ t, (i t).1 = t := by
    intro t
    by_cases h : t = 0
    · simp [i, h]
    · by_cases h' : IsTop d t
      · simp [i, h, h']
      · simp [i, h, h']
  have hinj : Function.Injective i := fun a b h => by rw [← hi1 a, ← hi1 b, h]
  have hsupp : Function.support (fun q => Z.indicator
      (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆ Set.range i := by
    intro q hq
    have hq' : q ∈ Z := by
      by_contra hn; exact hq (Set.indicator_of_notMem hn _)
    have hlik : lik θ q.2.1 ≠ 0 := by
      intro h0; apply hq; simp only [Set.indicator_of_mem hq', h0, mul_zero, zero_mul]
    have hpos : ∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0 := by
      by_contra hn; exact hlik (lik_eq_zero hn)
    have hdev : devsQ (sigD E d) q.1 q.2.1 q.2.2 = prefDevs (sigD E d) q.1 [x] := by
      rw [prefDevs_single]; exact R.inj _ _ _ _ hq'.2.2
    rcases classify_headD d E H hnr hq'.2.1 hq'.1.2 hdev hpos with ⟨h1, h2, h3⟩ |
      ⟨h1, h1', h2, h3⟩ | ⟨h1, h1', h2, h3⟩
    · exact ⟨0, by simp only [i, if_true]; ext <;> simp [h1, h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show q.1 ≠ 0 by omega), if_neg h1']; ext <;> simp [h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show q.1 ≠ 0 by omega), if_pos h1']; ext <;> simp [h2, h3]⟩
  rw [← Function.Injective.tsum_eq hinj hsupp]
  have hnotZ : ∀ {t : ℕ} {r : Hist Θ},
      expDevs (sigD E d) t [x] r ≠ [] ∨ discDevs (sigD E d) t (x :: r) ∅ ≠ [] →
      (t, x :: r, (∅ : Finset ℕ)) ∉ Z := by
    intro t r h hm
    have hdev : devsQ (sigD E d) t (x :: r) ∅ = prefDevs (sigD E d) t [x] := by
      rw [prefDevs_single]; exact R.inj _ _ _ _ hm.2.2
    obtain ⟨h1, -, h3⟩ := expDevs_of_head d E hdev
    rcases h with h | h
    · exact h h1
    · exact h h3
  have hval : ∀ t, Z.indicator (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) (i t) =
      if t = 0 then p 0 * lik θ [x] else if IsTop d t then
        p t * lik θ [x] * (nextD E d t [x] (some (ejAt E d [x])) *
          ejAt E d [x] θ (ocode Θ (none : Option A)))
      else p t * lik θ [x] * (nextD E d t [x] (some revE) * ENNReal.ofReal (d.cL x θ)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [i, if_true]
      by_cases hp : p 0 = 0
      · rw [hp, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      · have hF : Feas0 p 0 [x] ∅ := ⟨hp, by simp, by simp, by simp⟩
        rw [Set.indicator_of_mem (show ((0 : ℕ), [x], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show R.κ' 0 (devsQ G 0 [x] ∅) = _
          rw [devsQ_head0D d E x]⟩)]
        rw [show Fd G 0 [x] ∅ = 1 from Fd_head0D d E x, mul_one]
    have ht1 : 1 ≤ t := by omega
    by_cases htop : IsTop d t
    · simp only [i, if_neg ht, if_pos htop]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      by_cases he : nextD E d t [x] (some (ejAt E d [x])) = 0
      · rw [he, zero_mul, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        unfold cHD
        rw [List.cons_append]
        refine hnotZ (Or.inl ?_)
        simp only [List.cons_append, List.nil_append, expDevs]
        rw [if_pos (show (sigD E d).next t [x] (some (ejAt E d [x], ocode Θ (none : Option A)).1) = 0
          from he)]
        simp
      have hF : Feas0 p t (cHD d E t x) ∅ :=
        ⟨hp, by simp [cHD], by rw [cHD_length d E ht1], by simp⟩
      rw [Set.indicator_of_mem (show (t, cHD d E t x, (∅ : Finset ℕ)) ∈ Z from
        ⟨⟨hF, by simp [disclosed, cHD]⟩, hF, by
        show R.κ' t (devsQ G t (cHD d E t x) ∅) = _
        rw [devsQ_topD d E htop ht1 hnr he, prefDevs_single]
        exact R.share t 0 _ (prefDevs_single_pos _ 0 x)⟩)]
      rw [show Fd G t (cHD d E t x) ∅ = nextD E d t [x] (some (ejAt E d [x])) from
        Fd_topD d E htop ht1 hnr he, lik_cHD]
      ring
    · simp only [i, if_neg ht, if_neg htop]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      by_cases he : nextD E d t [x] (some revE) = 0
      · rw [he, zero_mul, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        refine hnotZ (Or.inl ?_)
        simp only [expDevs]
        rw [if_pos (show (sigD E d).next t [x] (some (revE, code θ).1) = 0 from he)]
        simp
      have hF : Feas0 p t [x, (revE, code θ)] ∅ := ⟨hp, by simp, by simp; omega, by simp⟩
      rcases (hc θ).1.lt_or_eq with hc0 | hc0
      · rw [Set.indicator_of_mem (show (t, [x, (revE, code θ)], (∅ : Finset ℕ)) ∈ Z from
          ⟨⟨hF, by simp [disclosed]⟩, hF, by
          show R.κ' t (devsQ G t [x, (revE, code θ)] ∅) = _
          rw [devsQ_revD d E ht1 hnr htop hθ he hc0 (hc θ).2, prefDevs_single]
          exact R.share t 0 _ (prefDevs_single_pos _ 0 x)⟩)]
        rw [show Fd G t [x, (revE, code θ)] ∅ = _ from
          Fd_revD d E ht1 hnr htop hθ he hc0 (hc θ).2, lik_rev]
      · rw [← hc0, ENNReal.ofReal_zero, mul_zero, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        refine hnotZ (Or.inr ?_)
        unfold discDevs
        rw [if_pos]
        · simp
        · change discD E d t _ ∅ = 0
          rw [discD_rev d E htop, decode_code, ← hc0, mixD_empty le_rfl zero_le_one,
            ENNReal.ofReal_zero]
  rw [tsum_congr hval, tsum_headD d E p x]
  rfl
theorem devs_headD {x : Experiment Θ × ℕ} {P : Play Θ} (hP : P ∈ recvInfo p [x]) :
    ∃ l, devs (GD E d) P = prefDevs (GD E d) 0 [x] ++ l := by
  obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
    cases hh : P.hs with
    | nil => exact absurd hh hP.1.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hd := hP.2
  rw [hy] at hd
  simp only [disclosed, List.cons.injEq] at hd
  rw [hd.1] at hy
  refine ⟨expDevs (GD E d) P.t [x] r ++ stopDevs (GD E d) P.t P.hs ++
    discDevs (GD E d) P.t P.hs P.D, ?_⟩
  rw [devs, hy, prefDevs_cons, prefDevs_single]
  simp only [List.append_assoc]
theorem recvBelief_headD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1)
    (hW : ∑ θ, E.prior θ * WHD d E p x θ ≠ 0) (θ : Θ) :
    recvBelief (νD E p d) p [x] θ =
      ((E.prior θ * WHD d E p x θ) / ∑ θ', E.prior θ' * WHD d E p x θ').toReal := by
  set G := GD E d with hG
  set R := rankD E
  set L := genLex E p G R
  have hS := S_headD d E p H hnr hc
  refine L.recvBelief_eq E.prior [x] (R.κ' 0 (prefDevs G 0 [x])) ?hk ?hmin
    (WHD d E p x) (fun θ => hS θ) θ
  case hk =>
    obtain ⟨θ1, -, hθ1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
    have hθ1' : L.S (recvInfo p [x] ∩ {P | P.θ = θ1} ∩
        L.cls (R.κ' 0 (prefDevs G 0 [x]))) ≠ 0 := by
      rw [hS θ1]; exact hθ1
    obtain ⟨P, hP, -⟩ := LexData_exists_of_S_ne L hθ1'
    exact ⟨P, hP.1.1, hP.2.2⟩
  case hmin =>
    intro P hP
    obtain ⟨l, hl⟩ := devs_headD d E p hP
    show R.κ' 0 _ ≤ R.κ' P.t (devs G P)
    rw [hl, R.share 0 P.t _ (prefDevs_single_pos _ 0 x)]
    rcases eq_or_ne l [] with h0 | h0
    · rw [h0, List.append_nil]
    · exact (R.mono _ _ _ h0).le
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
section Keys
variable (E : Environment Θ A)
theorem keyD_le_len {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s')
    (h1 : flD A t s = flD A t' s') (h2 : tot s = tot s')
    (h3 : dd (zrevE A) s = dd (zrevE A) s')
    (h4 : cth (zrevE A) (rkZ E) s = cth (zrevE A) (rkZ E) s') : s.length ≤ s'.length := by
  unfold keyD at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, h4, lt_self_iff_false, false_or, true_and] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem keyD_le_wcode {t t' : ℕ} {s s' : Sig Θ} (h : keyD E t s ≤ keyD E t' s')
    (h1 : flD A t s = flD A t' s') (h2 : tot s = tot s')
    (h3 : dd (zrevE A) s = dd (zrevE A) s')
    (h4 : cth (zrevE A) (rkZ E) s = cth (zrevE A) (rkZ E) s') (h5 : s.length = s'.length) :
    wcodeD A s ≤ wcodeD A s' := by
  unfold keyD at h
  simp only [Prod.Lex.toLex_le_toLex, h1, h2, h3, h4, h5, lt_self_iff_false, false_or,
    true_and] at h
  exact h
end Keys
theorem desHeadD_of_wcodeD_le {s s' : Sig Θ} (h : wcodeD A s ≤ wcodeD A s')
    (hs' : desHeadD A s') : desHeadD A s := by
  by_contra hn
  unfold wcodeD at h
  rw [if_pos hs', if_neg hn] at h
  have h1 := Ordinal.typein_lt_type (@WellOrderingRel (Sig Θ)) s'
  have h2 : Ordinal.type (@WellOrderingRel (Sig Θ)) ≤
      Ordinal.type (@WellOrderingRel (Sig Θ)) + Ordinal.typein (@WellOrderingRel (Sig Θ)) s :=
    le_self_add
  exact absurd (h2.trans h) (not_le.2 h1)
theorem desHeadD_mem {s : Sig Θ} (h : desHeadD A s) : ∃ o, (1, SAct.exp (zrevE A) o) ∈ s := by
  rcases h with ⟨o, rfl⟩ | ⟨σ0, o0, o, rfl⟩
  · exact ⟨o, by simp⟩
  · exact ⟨o, by simp⟩
variable (d : DData Θ A) (E : Environment Θ A)
theorem desHeadD_head (G : SenderStrategy Θ) (x : Experiment Θ × ℕ) (o : ℕ) :
    desHeadD A (prefDevs G 0 [x] ++ [(1, SAct.exp (zrevE A) o)]) := by
  by_cases h : G.init x.1 = 0
  · right; exact ⟨x.1, x.2, o, by simp [prefDevs, expDevs, h]⟩
  · left; exact ⟨o, by simp [prefDevs, expDevs, h]⟩
theorem unifs_of_revealed {t : ℕ} {θ : Θ} :
    ∀ (ys pre : Hist Θ), pre ≠ [] → chainOut (ejAt E d) pre = none → Revealed pre →
      expDevs (sigD E d) t pre ys = [] → (∀ y ∈ ys, y.1 θ y.2 ≠ 0) →
      (pre ++ ys).length ≤ t + 1 → ys = List.replicate ys.length unifP := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro pre hne hc hr hdev hpos hlen
    simp only [expDevs, List.append_eq_nil_iff] at hdev
    obtain ⟨h1, h2⟩ := hdev
    have hlen' : pre.length < t + 1 := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have hy1 : y.1 = unifE := by
      by_contra hne'
      have : (sigD E d).next t pre (some y.1) = 0 := by
        show nextD E d t pre (some y.1) = 0
        rw [nextD_rev E d hlen' hc hr]
        split_ifs
        · rw [PMF.pure_apply, if_neg (fun h => hne' (Option.some.inj h))]
        · simp [PMF.pure_apply]
      rw [if_pos this] at h1; simp at h1
    have hy2 : y.2 = 0 := by
      have := hpos y (by simp); rw [hy1] at this; exact unifE_ne this
    have hy : y = unifP := Prod.ext hy1 hy2
    subst hy
    have hc' : chainOut (ejAt E d) (pre ++ [unifP]) = none := by
      unfold unifP; rw [chainOut_snoc_unif]; exact hc
    have hr' : Revealed (pre ++ [unifP]) := by rw [Revealed, St_snoc_unif]; exact hr
    have := ih _ (by simp) hc' hr' h2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      (by simpa using hlen)
    rw [List.length_cons, List.replicate_succ, ← this]
variable [Nonempty A] (p : PMF ℕ)
theorem recvBelief_head_des {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty)
    (hth0 : d.th0 x = thG E [x]) (hvL : d.vL x = E.uState (d.th0 x))
    (hempty : ∀ P ∈ recvInfo p [x], devs (GD E d) P ≠ prefDevs (GD E d) 0 [x])
    (ht : ∃ t, 1 ≤ t ∧ p t ≠ 0 ∧ (d.m x = 0 ∨ t ≤ d.m x)) (θ : Θ) :
    recvBelief (νD E p d) p [x] θ = if θ = d.th0 x then 1 else 0 := by
  classical
  obtain ⟨t, ht1, hpt, hmt⟩ := ht
  set G := GD E d with hG
  set θ0 := d.th0 x with hθ0
  have hθ0S : θ0 ∈ St [x] := by rw [hth0]; exact (thG_spec E hS).1
  set zc := zcode A θ0 with hzc
  set hsQ : Hist Θ := [x, (zrevE A, zc)] with hhsQ
  have hθQ : θ0 ∈ St hsQ := by
    refine mem_St.2 fun y hy => ?_
    simp only [hhsQ, List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact mem_St.1 hθ0S _ (by simp)
    · simp [zrevE, PMF.pure_apply, zc]
  have hrQ : Revealed hsQ := revealed_of_zrevE E (h := [x]) ⟨θ0, hθQ⟩
  have hStQ : St hsQ = {θ0} := by
    obtain ⟨θ1, h1⟩ := hrQ
    rw [h1] at hθQ ⊢; rw [Finset.mem_singleton.1 hθQ]
  have hthQ : thG E hsQ = θ0 := by
    have := (thG_spec E ⟨θ0, hθQ⟩).1; rw [hStQ] at this; exact Finset.mem_singleton.1 this
  have hcQ : chainOut (ejAt E d) hsQ = none := chainOut_snoc_zrevE E d [x] zc
  have hnUQ : nU hsQ = 0 := by
    have : ((zrevE A : Experiment Θ), zc) ≠ unifP :=
      fun h => zrevE_ne_unifE E (congrArg Prod.fst h)
    simp [hhsQ, nU, this]
  have hhdQ : hd hsQ = x := rfl
  set Q : Play Θ := ⟨θ0, t, hsQ, ∅⟩ with hQdef
  have hQ : Q ∈ recvInfo p [x] := by
    refine ⟨⟨hpt, by simp [Q, hsQ], by simp [Q, hsQ]; omega, mem_St.1 hθQ, by simp [Q]⟩, ?_⟩
    show disclosed hsQ ∅ = [x]
    simp [hhsQ, disclosed]
  have hpref : prefDevs G t hsQ = prefDevs G 0 [x] ++ [(1, SAct.exp (zrevE A) zc)] := by
    rw [hhsQ, show ([x, (zrevE A, zc)] : Hist Θ) = [x] ++ [(zrevE A, zc)] from rfl,
      prefDevs_snoc _ _ _ (by simp),
      if_pos (show (sigD E d).next t [x] (some (zrevE A, zc).1) = 0 from nextD_zrevE d E t _),
      prefDevs_single]
    rfl
  have hstop : stopDevs G t hsQ = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, h0⟩
    change nextD E d t hsQ none = 0 at h0
    simp only [hhsQ, List.length_cons, List.length_nil] at hl
    rw [nextD_rev E d (by simp [hhsQ]; omega) hcQ hrQ, if_neg] at h0
    · simp [PMF.pure_apply] at h0
    · rintro ⟨h1, h2, -⟩
      unfold need at h1 h2
      rw [hnUQ, hhdQ] at h1 h2
      simp only [hhsQ, List.length_cons, List.length_nil] at h2
      omega
  have hdisc : G.disclose t hsQ ∅ ≠ 0 := by
    change discD E d t hsQ ∅ ≠ 0
    unfold discD
    rw [if_neg (by simp [hhsQ]), dif_neg, if_neg (fun h' => h'.2.2 hcQ), if_pos hrQ,
      PMF.pure_apply, if_pos]
    · simp
    · unfold revD
      rw [if_neg, if_neg]
      · rw [hthQ, hhdQ, hvL]
        rintro (h | ⟨-, h⟩)
        · exact lt_irrefl _ h
        · exact h rfl
      · rintro ⟨hc, hm⟩
        unfold Certified at hc
        rw [hnUQ, hhdQ] at hc
        rw [hhdQ] at hm
        omega
    · rintro ⟨x', s', h', -⟩
      simp only [hhsQ, List.cons.injEq, Prod.mk.injEq, and_true] at h'
      exact zrevE_ne_revE E h'.2.1
  have hdevsQ : devsQ G t hsQ ∅ = prefDevs G 0 [x] ++ [(1, SAct.exp (zrevE A) zc)] := by
    unfold devsQ discDevs
    rw [hpref, hstop, if_neg hdisc]
    simp
  have hflQ : flD A t (devsQ G t hsQ ∅) = 0 := by
    unfold flD
    rw [if_neg]
    rintro ⟨hex, -, hz⟩
    unfold Bnd.exh at hex
    split_ifs at hex with hcond
    obtain ⟨-, σ, o, hmem⟩ := hcond
    rw [hdevsQ, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · have := prefDevs_single_pos G 0 x _ hmem
      simp at this; omega
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨h1, -⟩ := hmem
      apply hz
      rw [hdevsQ, firstExp_append_none _ _ _ (firstExp_none _ _ fun e he => by
        have := prefDevs_single_pos G 0 x e he; omega), ← h1]
      exact firstExp_cons_self _ _ _ _
  have htotQ : tot (devsQ G t hsQ ∅) = 0 := by
    rw [hdevsQ]
    unfold tot
    rw [Bnd.nDisc_append, Bnd.nStop_append, nDisc_prefDevs', nStop_prefDevs']
    simp [Bnd.nDisc, Bnd.nStop, Bnd.isDisc, Bnd.isStop]
  have hndQ : nDisc (devsQ G t hsQ ∅) = 0 := by unfold tot at htotQ; omega
  have hddQ : dd (zrevE A) (devsQ G t hsQ ∅) = 1 := dd_of_nDisc (zrevE A) hndQ
  have hcthQ : cth (zrevE A) (rkZ E) (devsQ G t hsQ ∅) = 0 := cth_of_dd (zrevE A) (rkZ E) hddQ
  set L := genLex E p G (rankD E) with hL
  have hB : (recvInfo p [x] ∩ feasibleSet p).Nonempty := ⟨Q, hQ, hQ.1⟩
  obtain ⟨P0, hP0, hP0k⟩ := L.key_mem _ hB
  refine InfraR.LexData.recvBelief_single L [x] (L.key _ hB) ⟨P0, hP0.1, hP0k⟩
    (fun P hP => L.key_le _ hB ⟨hP, hP.1⟩) θ0 ?_ θ
  intro P hP hPk
  have hle : L.κ P ≤ L.κ Q := hPk ▸ L.key_le _ hB ⟨hQ, hQ.1⟩
  change keyD E P.t (devs G P) ≤ keyD E t (devsQ G t hsQ ∅) at hle
  have e1 : flD A P.t (devs G P) = 0 := by
    have := keyD_le_fl E hle; omega
  have e2 : tot (devs G P) = 0 := by
    have := keyD_le_tot E hle (by rw [e1, hflQ]); omega
  have hnd : nDisc (devs G P) = 0 := by unfold tot at e2; omega
  have hnst : nStop (devs G P) = 0 := by unfold tot at e2; omega
  have e3 : dd (zrevE A) (devs G P) = 1 := dd_of_nDisc (zrevE A) hnd
  have e4 : cth (zrevE A) (rkZ E) (devs G P) = 0 := cth_of_dd (zrevE A) (rkZ E) e3
  have e5 := keyD_le_len E hle (by rw [e1, hflQ]) (by rw [e2, htotQ]) (by rw [e3, hddQ])
    (by rw [e4, hcthQ])
  obtain ⟨l, hl⟩ := devs_headD d E p hP
  rw [← hG] at hl
  have hl0 : l ≠ [] := by
    rintro rfl; exact hempty P hP (by rw [hl, List.append_nil])
  have hlen1 : l.length = 1 := by
    rw [hl, hdevsQ] at e5
    simp only [List.length_append, List.length_singleton] at e5
    have := List.length_pos_iff.2 hl0
    omega
  have e6 := keyD_le_wcode E hle (by rw [e1, hflQ]) (by rw [e2, htotQ]) (by rw [e3, hddQ])
    (by rw [e4, hcthQ]) (by rw [hl, hdevsQ]; simp [hlen1])
  have hdes := desHeadD_of_wcodeD_le e6 (by rw [hdevsQ]; exact desHeadD_head G x zc)
  obtain ⟨o, ho⟩ := desHeadD_mem hdes
  have hol : (1, SAct.exp (zrevE A) o) ∈ l := by
    rw [hl, List.mem_append] at ho
    rcases ho with h | h
    · have := prefDevs_single_pos G 0 x _ h; simp at this
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, P.hs = x :: r := by
    obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
      cases hh : P.hs with
      | nil => exact absurd hh hP.1.2.1
      | cons y r => exact ⟨y, r, rfl⟩
    have hd := hP.2
    rw [hy] at hd
    simp only [disclosed, List.cons.injEq] at hd
    exact ⟨r, by rw [hy, hd.1]⟩
  have hdecomp : devs G P = prefDevs G 0 [x] ++
      (expDevs G P.t [x] r ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [devs, hr, prefDevs_cons, prefDevs_single]; simp only [List.append_assoc]
  have hl' : l = expDevs G P.t [x] r ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D :=
    List.append_cancel_left (hl.symm.trans hdecomp)
  have hst0 : stopDevs G P.t P.hs = [] := by
    rw [devs_eq, nStop_devsQ] at hnst
    unfold stopDevs at hnst ⊢
    split_ifs at hnst ⊢ with hc
    · simp [Bnd.nStop, Bnd.isStop] at hnst
    · rfl
  have hdc0 : discDevs G P.t P.hs P.D = [] := by
    unfold discDevs
    rw [if_neg (disclose_ne_of_nDisc (by rw [← devs_eq]; exact hnd))]
  rw [hst0, hdc0, List.append_nil, List.append_nil] at hl'
  have hD0 : P.D = ∅ := D_empty_of_disclosed (y := x) (r := r) (by rw [← hr]; exact hP.2)
    (by have := hP.1.2.2.2.2; rw [hr] at this; simpa using this)
  obtain ⟨z, r', rfl⟩ : ∃ z r', r = z :: r' := by
    cases r with
    | nil => rw [hl'] at hlen1; simp [expDevs] at hlen1
    | cons z r' => exact ⟨z, r', rfl⟩
  have hexp1 : expDevs G P.t [x] (z :: r') = (if G.next P.t [x] (some z.1) = 0 then
      [(1, SAct.exp z.1 z.2)] else []) ++ expDevs G P.t [x, z] r' := rfl
  have hpos2 : ∀ e ∈ expDevs G P.t [x, z] r', 2 ≤ e.1 := by
    intro e he
    have := (expDevs_pos G P.t r' [x, z] e he).1
    simpa using this
  have hz : z = (zrevE A, o) ∧ expDevs G P.t [x, z] r' = [] := by
    rw [hl', hexp1] at hol hlen1
    split_ifs at hol hlen1 with hn
    · have h2 : expDevs G P.t [x, z] r' = [] := by
        simp only [List.singleton_append, List.length_cons] at hlen1
        exact List.length_eq_zero_iff.1 (by omega)
      rw [h2] at hol
      simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq, true_and,
        SAct.exp.injEq] at hol
      exact ⟨Prod.ext hol.1.symm hol.2.symm, h2⟩
    · simp only [List.nil_append] at hol
      have := hpos2 _ hol
      simp at this
  obtain ⟨rfl, hr'⟩ := hz
  have hcons := hP.1.2.2.2.1
  rw [hr] at hcons
  have ho' : o = zcode A P.θ := by
    have := hcons (zrevE A, o) (by simp)
    simp only [zrevE, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at this
    exact this
  have hPx : P.θ ∈ St [x] := by
    rw [← hP.2]; exact St_disclosed P.hs P.D (mem_St.2 hP.1.2.2.2.1)
  have hθ2 : P.θ ∈ St [x, (zrevE A, o)] := mem_St.2 fun y hy => hcons y (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl <;> simp)
  have hr2 : Revealed [x, (zrevE A, o)] := revealed_of_zrevE E (h := [x]) ⟨P.θ, hθ2⟩
  have hc2 : chainOut (ejAt E d) [x, (zrevE A, o)] = none := chainOut_snoc_zrevE E d [x] o
  have hlenP := hP.1.2.2.1
  rw [hr] at hlenP
  have hunif := unifs_of_revealed d E (t := P.t) (θ := P.θ) r' [x, (zrevE A, o)] (by simp) hc2 hr2 hr'
    (fun w hw => hcons w (by simp [hw])) (by simpa using hlenP)
  set hsP := [x, (zrevE A, o)] ++ List.replicate r'.length unifP with hhsP
  have hhs : P.hs = hsP := by rw [hr, hhsP, ← hunif]; rfl
  have hStP : St hsP = {P.θ} := by
    rw [hhsP, St_unifs]
    obtain ⟨θ1, h1⟩ := hr2
    rw [h1] at hθ2 ⊢; rw [Finset.mem_singleton.1 hθ2]
  have hrP : Revealed hsP := ⟨P.θ, hStP⟩
  have hthP : thG E hsP = P.θ := by
    have := (thG_spec E ⟨P.θ, by rw [hStP]; simp⟩).1; rw [hStP] at this
    exact Finset.mem_singleton.1 this
  have hcP : chainOut (ejAt E d) hsP = none := by rw [hhsP, chainOut_unifs']; exact hc2
  have hhdP : hd hsP = x := rfl
  have hdiscP : discD E d P.t hsP ∅ ≠ 0 := by
    have := disclose_ne_of_nDisc (G := G) (t := P.t) (hs := P.hs) (D := P.D)
      (by rw [← devs_eq]; exact hnd)
    rw [hhs, hD0] at this; exact this
  unfold discD at hdiscP
  rw [if_neg (by simp [hhsP]), dif_neg, if_neg (fun h' => h'.2.2 hcP), if_pos hrP,
    PMF.pure_apply] at hdiscP
  · have hrev : revD E d hsP = ∅ := by
      by_contra hne; exact hdiscP (if_neg (fun h => hne h.symm))
    unfold revD at hrev
    split_ifs at hrev with hc1 hc2' hc3
    · exact absurd hrev (allD_ne_empty (by rw [hhsP]; simp))
    · exact absurd hrev (certD_ne_empty d (by rw [hhsP]; simp) hc1.1 hc1.2)
    · exact absurd hrev (allD_ne_empty (by rw [hhsP]; simp))
    · rw [hthP, hhdP, hvL] at hc3
      have hle0 : E.uState θ0 ≤ E.uState P.θ := by
        rw [hth0]
        exact uState_le_of_uRank_le E ((thG_spec E hS).2 P.θ hPx)
      by_contra hne
      apply hc3
      rcases hle0.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hne⟩
  · rintro ⟨x', s', h', -⟩
    simp only [hhsP, List.cons_append, List.cons.injEq] at h'
    obtain ⟨-, h2, -⟩ := h'
    exact zrevE_ne_revE E (congrArg Prod.fst h2)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
noncomputable def hmD (x : Experiment Θ × ℕ) : Hist Θ := [x] ++ List.replicate (d.m x) unifP
noncomputable def cMD (t : ℕ) (x : Experiment Θ × ℕ) : Hist Θ :=
  hmD d x ++ [(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++
    List.replicate (t - d.m x - 1) unifP
theorem hmD_ne (x : Experiment Θ × ℕ) : hmD d x ≠ [] := by simp [hmD]
theorem hd_hmD (x : Experiment Θ × ℕ) (l : Hist Θ) : hd (hmD d x ++ l) = x := by
  rw [hd_append (hmD_ne d x)]; rfl
theorem nU_hmD (x : Experiment Θ × ℕ) : nU (hmD d x) = d.m x := by
  unfold hmD; rw [nU_unifs (by simp), nU_single]; simp
theorem Certified_hmD (x : Experiment Θ × ℕ) (l : Hist Θ) : Certified d (hmD d x ++ l) := by
  refine Certified_append d (hmD_ne d x) ?_ l
  unfold Certified; rw [nU_hmD, show hd (hmD d x) = x from by
    have := hd_hmD d x []; simpa using this]
theorem St_hmD (x : Experiment Θ × ℕ) : St (hmD d x) = St [x] := by unfold hmD; rw [St_unifs]
theorem chainOut_hmD (x : Experiment Θ × ℕ) : chainOut (ejAt E d) (hmD d x) = none := by
  unfold hmD; rw [chainOut_unifs']; exact chainOut_single' _ x
theorem nU_disclosed_le (hs : Hist Θ) (D : Finset ℕ) : nU (disclosed hs D) ≤ nU hs := by
  classical
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    unfold nU
    simp only [disclosed, List.tail_cons]
    apply List.Sublist.length_le
    apply List.Sublist.filter
    have h := (List.filter_sublist (p := fun y : (Experiment Θ × ℕ) × ℕ => decide (y.2 ∈ D))
      (l := rest.zipIdx 1)).map Prod.fst
    rwa [List.zipIdx_map_fst] at h
open Classical in
theorem nextD_cert {t : ℕ} {h : Hist Θ} (hc : Certified d h) (hnr : ¬ Revealed h)
    (hch : chainOut (ejAt E d) h = none) (hl : h.length < t + 1) :
    nextD E d t h = if IsTop d t then PMF.pure (some (ejAt E d h)) else PMF.pure (some revE) := by
  classical
  have hneed : need d h = 0 := by unfold need; unfold Certified at hc; omega
  unfold nextD
  rw [if_neg (by omega), if_neg (fun h' => h'.2 hch), if_neg hnr]
  by_cases htop : IsTop d t
  · rw [if_pos htop, if_pos htop, if_pos hneed]
  · rw [if_neg htop, if_neg htop, if_pos hneed]
variable [Nonempty A] {p : PMF ℕ}
theorem unif_path' (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ}
    (hnr : ¬ Revealed [x]) (hmt : d.m x ≤ t)
    (htop : IsTop d t → d.m x + 1 ≤ t ∨ LP.lpVal E (d.vL x) (naiveBelief E [x]) ≤ d.vH x) :
    ∀ (r : Hist Θ) (j : ℕ), 1 ≤ j → j ≤ d.m x →
      expDevs (sigD E d) t ([x] ++ List.replicate j unifP) r = [] → (∀ y ∈ r, y.1 θ y.2 ≠ 0) →
      (∃ r'', r = List.replicate (d.m x - j) unifP ++ r'' ∧
          expDevs (sigD E d) t (hmD d x) r'' = []) ∨
        (r = List.replicate r.length unifP ∧ j + r.length < d.m x) := by
  intro r
  induction r with
  | nil =>
    intro j hj hjm _ _
    by_cases hmj : j = d.m x
    · left; refine ⟨[], by simp [hmj], rfl⟩
    · right; exact ⟨rfl, by simp; omega⟩
  | cons y r ih =>
    intro j hj hjm hdev hpos
    by_cases hmj : j = d.m x
    · left
      refine ⟨y :: r, by simp [hmj], ?_⟩
      unfold hmD; rw [← hmj]; exact hdev
    simp only [expDevs, List.append_eq_nil_iff] at hdev
    obtain ⟨h1, h2⟩ := hdev
    have hnext := nextD_unifs d E H hnr hj (by omega) hmt htop
    have hy1 : y.1 = unifE := by
      by_contra hne'
      have : (sigD E d).next t ([x] ++ List.replicate j unifP) (some y.1) = 0 := by
        show nextD E d t _ (some y.1) = 0
        rw [hnext, PMF.pure_apply, if_neg (fun h => hne' (Option.some.inj h))]
      rw [if_pos this] at h1; simp at h1
    have hy2 : y.2 = 0 := by
      have := hpos y (by simp); rw [hy1] at this; exact unifE_ne this
    have hy : y = unifP := Prod.ext hy1 hy2
    subst hy
    have hrep : [x] ++ List.replicate j unifP ++ [unifP] = [x] ++ List.replicate (j + 1) unifP := by
      rw [List.replicate_succ', List.append_assoc]
    rw [hrep] at h2
    rcases ih (j + 1) (by omega) (by omega) h2 (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      with ⟨r'', h3, h4⟩ | ⟨h3, h4⟩
    · left
      refine ⟨r'', ?_, h4⟩
      rw [h3, ← List.cons_append]
      congr 1
      rw [← List.replicate_succ]
      congr 1; omega
    · right
      refine ⟨?_, by simp; omega⟩
      rw [List.length_cons, List.replicate_succ, ← h3]
structure CertHyp (E : Environment Θ A) (d : DData Θ A) (x : Experiment Θ × ℕ) : Prop where
  hm1 : 1 ≤ d.m x
  hPart : ∀ j, 1 ≤ j → j < d.m x → RtD E d ([x] ++ List.replicate j unifP) ≤ d.vH x
  hJ : ∀ (a : A) (s : ℕ), s = ocode Θ (some a) → (∃ N, d.Ntop = some N) →
    (St (hmD d x ++ [(ejAt E d (hmD d x), s)])).Nonempty →
    ¬ E.uBar (naiveBelief E (hmD d x ++ [(ejAt E d (hmD d x), s)])) < d.vH x
theorem disclosed_hmD_sub (x : Experiment Θ × ℕ) (D : Finset ℕ) :
    ∃ j, j ≤ d.m x ∧ disclosed (hmD d x) D = [x] ++ List.replicate j unifP := by
  classical
  unfold hmD
  simp only [List.singleton_append, disclosed]
  set l := ((List.replicate (d.m x) unifP).zipIdx 1).filter
    (fun y : (Experiment Θ × ℕ) × ℕ => decide (y.2 ∈ D))
  have hsub : List.Sublist (l.map Prod.fst) (List.replicate (d.m x) unifP) := by
    have h := (List.filter_sublist (p := fun y : (Experiment Θ × ℕ) × ℕ => decide (y.2 ∈ D))
      (l := (List.replicate (d.m x) unifP).zipIdx 1)).map Prod.fst
    rwa [List.zipIdx_map_fst] at h
  obtain ⟨j, hj, hl⟩ := List.sublist_replicate_iff.1 hsub
  exact ⟨j, hj, by rw [hl]⟩
theorem argD_hmD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hC : CertHyp E d x) :
    argD E d (hmD d x) = certD d (hmD d x) := by
  have hcert : Certified d (hmD d x) := by simpa using Certified_hmD d x []
  have hhd : hd (hmD d x) = x := by simpa using hd_hmD d x []
  unfold argD
  rw [if_pos]
  refine ⟨hcert, fun D hD => ?_⟩
  rw [RtD_cert d E (hmD_ne d x) hcert (by rw [hhd]; exact hC.hm1), hhd]
  obtain ⟨j, hj, hdis⟩ := disclosed_hmD_sub d x D
  rw [hdis]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    unfold RtD; rw [if_pos (by simp)]
    exact H.hVH x hC.hm1
  · rcases hj.lt_or_eq with hlt | heq
    · exact hC.hPart j h0 hlt
    · subst heq
      unfold RtD
      rw [if_neg (by simp; omega), if_pos ⟨hC.hm1, by simp; rfl⟩]
      exact le_rfl
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
theorem chainOut_snoc_revD (h : Hist Θ) (s : ℕ) :
    chainOut (ejAt E d) (h ++ [((revE : Experiment Θ), s)]) = none :=
  chainOut_snoc_revE E d.Jf h s
theorem St_single_of_revE {h : Hist Θ} {θ : Θ} (hθ : θ ∈ St (h ++ [((revE : Experiment Θ), code θ)])) :
    St (h ++ [((revE : Experiment Θ), code θ)]) = {θ} := by
  ext θ'
  simp only [Finset.mem_singleton]
  constructor
  · intro h'
    have := mem_St.1 h' (revE, code θ) (by simp)
    exact (code_inj (revE_ne this)).symm ▸ rfl
  · rintro rfl; exact hθ
variable [Nonempty A] {p : PMF ℕ}
theorem stop_after_rev {t : ℕ} {h : Hist Θ} {θ : Θ} (hne : h ≠ []) (ht : ¬ IsTop d t)
    (hθ : θ ∈ St (h ++ [((revE : Experiment Θ), code θ)]))
    (hneed : need d (h ++ [((revE : Experiment Θ), code θ)]) = 0 ∨
      t + 1 - (h.length + 1) < need d (h ++ [((revE : Experiment Θ), code θ)]))
    {r : Hist Θ} (hr : expDevs (sigD E d) t (h ++ [((revE : Experiment Θ), code θ)]) r = [])
    (hl : (h ++ [((revE : Experiment Θ), code θ)] ++ r).length ≤ t + 1) : r = [] := by
  cases r with
  | nil => rfl
  | cons w r' =>
    exfalso
    simp only [expDevs, List.append_eq_nil_iff] at hr
    have hrev : Revealed (h ++ [((revE : Experiment Θ), code θ)]) := ⟨θ, St_single_of_revE hθ⟩
    have : (sigD E d).next t (h ++ [((revE : Experiment Θ), code θ)]) (some w.1) = 0 := by
      show nextD E d t _ (some w.1) = 0
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      rw [nextD_rev E d (by simp; omega) (chainOut_snoc_revD d E h _) hrev, if_neg]
      · simp [PMF.pure_apply]
      · rintro ⟨h1, h2, -⟩
        simp only [List.length_append, List.length_singleton] at h2
        omega
    rw [if_pos this] at hr; simp at hr
theorem classify_hmD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x) {θ : Θ} {t : ℕ} {hs : Hist Θ} {D : Finset ℕ} (hF : Feas0 p t hs D)
    (hdis : disclosed hs D = hmD d x)
    (hdev : devsQ (sigD E d) t hs D = prefDevs (sigD E d) t [x])
    (hpos : ∀ y ∈ hs, y.1 θ y.2 ≠ 0) :
    (t = d.m x ∧ hs = hmD d x ∧ D = certD d (hmD d x)) ∨
    (d.m x + 1 ≤ t ∧ ¬ IsTop d t ∧ hs = hmD d x ++ [(revE, code θ)] ∧
      D = certD d (hmD d x ++ [(revE, code θ)]) ∧ E.uState θ ≤ d.vH x) ∨
    (d.m x + 1 ≤ t ∧ IsTop d t ∧ hs = cMD d E t x ∧ D = certD d (cMD d E t x)) := by
  classical
  have hm1 := hC.hm1
  obtain ⟨y, r, rfl⟩ : ∃ y r, hs = y :: r := by
    cases hs with
    | nil => exact absurd rfl hF.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hy : y = x := by
    simp only [hmD, List.singleton_append, disclosed, List.cons.injEq] at hdis; exact hdis.1
  subst hy
  set G := sigD E d with hG
  have hsplit : (if G.init y.1 = 0 then [(0, SAct.exp y.1 y.2)] else []) ++ expDevs G t [y] r ++
      stopDevs G t (y :: r) ++ discDevs G t (y :: r) D =
      (if G.init y.1 = 0 then [(0, SAct.exp y.1 y.2)] else []) ++ [] := by
    have := hdev
    simp only [devsQ, prefDevs, expDevs] at this
    exact this
  obtain ⟨hexp, hst, hdd⟩ := devs_split hsplit
  have hdisc : G.disclose t (y :: r) D ≠ 0 := by
    intro h0; simp only [discDevs] at hdd; rw [if_pos h0] at hdd; simp at hdd
  have hnUdis : d.m y ≤ nU (y :: r) := by
    have h1 := nU_disclosed_le (y :: r) D
    rw [hdis, nU_hmD] at h1; exact h1
  have hlen := hF.2.2.1
  cases r with
  | nil => simp [nU] at hnUdis; omega
  | cons z r' =>
    simp only [List.length_cons] at hlen
    have ht : 1 ≤ t := by omega
    simp only [expDevs, List.append_eq_nil_iff] at hexp
    obtain ⟨hz, hr'⟩ := hexp
    have hznext : G.next t [y] (some z.1) ≠ 0 := by
      intro h0; rw [if_pos h0] at hz; simp at hz
    have hθy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
    rcases nextD_head d E ht hnr hznext with ⟨hnt, hz1, hm⟩ | ⟨htop, hz1, hm⟩ | ⟨hz1, _, hmt, htc⟩
    ·
      exfalso
      have hz2 : z.2 = code θ := by
        have := hpos z (by simp); rw [hz1] at this; exact revE_ne this
      have hzeq : z = (revE, code θ) := Prod.ext hz1 hz2
      subst hzeq
      have hθ2 : θ ∈ St ([y] ++ [((revE : Experiment Θ), code θ)]) :=
        mem_St.2 fun w hw => hpos w (by simp at hw ⊢; tauto)
      have hr0 := stop_after_rev d E (h := [y]) (by simp) hnt hθ2 (by
        unfold need
        rw [show ([y] ++ [((revE : Experiment Θ), code θ)]) = [y, (revE, code θ)] from rfl,
          nU_rev E y (code θ)]
        have : d.m (hd [y, ((revE : Experiment Θ), code θ)]) = d.m y := rfl
        rw [this]; simp only [List.length_singleton]; omega) hr' (by simpa using hlen)
      subst hr0
      rw [nU_rev E y (code θ)] at hnUdis
      omega
    ·
      exfalso
      obtain ⟨o, ho⟩ : ∃ o : Option A, z.2 = ocode Θ o := by
        have := hpos z (by simp); rw [hz1] at this; exact ejAt_support E d.Jf this
      have hzeq : z = (ejAt E d [y], ocode Θ o) := Prod.ext hz1 ho
      subst hzeq
      have hc2 : chainOut (ejAt E d) ([y] ++ [(ejAt E d [y], ocode Θ o)]) = some (ocode Θ o) :=
        chainOut_snoc_ej (ejAt E d) [y] (by simp) _
          (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
      have hunif := unifs_of_expDevsD d E (θ := θ) htop r' _ (by rw [hc2]; simp) hr'
        (fun w hw => hpos w (by simp [hw])) (by simp; omega)
      have hhs : y :: (ejAt E d [y], ocode Θ o) :: r' =
          ([y] ++ [(ejAt E d [y], ocode Θ o)]) ++ List.replicate r'.length unifP := by
        rw [← hunif]; rfl
      rw [hhs, nU_unifs (by simp)] at hnUdis
      have : nU ([y] ++ [(ejAt E d [y], ocode Θ o)]) = 0 := by
        have hne : (ejAt E d [y], ocode Θ o) ≠ unifP :=
          fun h => ejE_ne_unifE E _ _ (congrArg Prod.fst h)
        simp [nU, hne]
      rw [this] at hnUdis
      omega
    ·
      have hz2 : z.2 = 0 := by
        have := hpos z (by simp); rw [hz1] at this; exact unifE_ne this
      have hzeq : z = unifP := Prod.ext hz1 hz2
      subst hzeq
      have hr'' : expDevs G t ([y] ++ List.replicate 1 unifP) r' = [] := hr'
      rcases unif_path' d E H hnr hmt htc r' 1 le_rfl hm1 hr''
        (fun w hw => hpos w (by simp [hw])) with ⟨r'', hr1, hr2⟩ | ⟨hrep, hlt⟩
      · have hhs : y :: unifP :: r' = hmD d y ++ r'' := by
          obtain ⟨k, hk⟩ : ∃ k, d.m y = k + 1 := ⟨d.m y - 1, by omega⟩
          rw [hr1, hmD, hk, List.replicate_succ]
          simp
        have hlen2 : (hmD d y ++ r'').length ≤ t + 1 := by
          rw [← hhs]; simp only [List.length_cons]; omega
        rw [hhs] at hdisc hst hpos hF hdis ⊢
        have hcert : Certified d (hmD d y ++ r'') := Certified_hmD d y r''
        have hnr' : ¬ Revealed (hmD d y) := by rw [Revealed, St_hmD]; exact hnr
        have hlhm : (hmD d y).length = d.m y + 1 := by simp [hmD]
        cases r'' with
        | nil =>
          rw [List.append_nil] at hdisc hst hdis ⊢
          have htm : t = d.m y := by
            by_contra hne
            simp only [stopDevs] at hst
            rw [if_pos] at hst
            · simp at hst
            · refine ⟨by omega, ?_⟩
              show nextD E d t _ none = 0
              rw [nextD_cert d E (by simpa using hcert) hnr' (chainOut_hmD d E y) (by omega)]
              split_ifs <;> simp [PMF.pure_apply]
          refine Or.inl ⟨htm, rfl, ?_⟩
          have hdisc' : discD E d t (hmD d y) D ≠ 0 := hdisc
          unfold discD at hdisc'
          rw [if_neg (by omega), dif_neg, if_neg (fun h' => h'.2.2 (chainOut_hmD d E y)),
            if_neg hnr', argD_hmD d E H hC, PMF.pure_apply] at hdisc'
          · by_contra hne; exact hdisc' (if_neg hne)
          · rintro ⟨x', s', h', -⟩
            obtain ⟨k, hk⟩ : ∃ k, d.m y = k + 1 := ⟨d.m y - 1, by omega⟩
            unfold hmD at h'
            rw [hk, List.replicate_succ] at h'
            simp only [List.singleton_append, List.cons.injEq] at h'
            exact unifE_ne_revE E (congrArg Prod.fst h'.2.1)
        | cons w r3 =>
          simp only [expDevs, List.append_eq_nil_iff] at hr2
          obtain ⟨hw0, hr3⟩ := hr2
          have hwnext : G.next t (hmD d y) (some w.1) ≠ 0 := by
            intro h0; rw [if_pos h0] at hw0; simp at hw0
          simp only [List.length_append, List.length_cons] at hlen2
          have hlt : (hmD d y).length < t + 1 := by omega
          have hnc := nextD_cert d E (t := t) (by simpa using Certified_hmD d y [])
            hnr' (chainOut_hmD d E y) hlt
          change nextD E d t (hmD d y) (some w.1) ≠ 0 at hwnext
          rw [hnc] at hwnext
          have hmt' : d.m y + 1 ≤ t := by omega
          by_cases htop : IsTop d t
          ·
            rw [if_pos htop] at hwnext
            have hw1 : w.1 = ejAt E d (hmD d y) := Option.some.inj (pure_some_ne hwnext)
            obtain ⟨o, ho⟩ : ∃ o : Option A, w.2 = ocode Θ o := by
              have := hpos w (by simp); rw [hw1] at this; exact ejAt_support E d.Jf this
            have hweq : w = (ejAt E d (hmD d y), ocode Θ o) := Prod.ext hw1 ho
            subst hweq
            have hc2 : chainOut (ejAt E d) (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)]) =
                some (ocode Θ o) :=
              chainOut_snoc_ej (ejAt E d) (hmD d y) (hmD_ne d y) _
                (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
            have hunif := unifs_of_expDevsD d E (θ := θ) htop r3 _ (by rw [hc2]; simp) hr3
              (fun w hw => hpos w (by simp [hw])) (by simp; omega)
            have hhs2 : hmD d y ++ (ejAt E d (hmD d y), ocode Θ o) :: r3 =
                hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++ List.replicate r3.length unifP := by
              rw [← hunif]; simp
            rw [hhs2] at hdisc hst hdis ⊢
            have hco : chainOut (ejAt E d) (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP) = some (ocode Θ o) := by
              rw [chainOut_unifs', hc2]
            have hfull : r3.length = t - d.m y - 1 := by
              by_contra hne
              simp only [stopDevs] at hst
              rw [if_pos] at hst
              · simp at hst
              · refine ⟨by simp; omega, ?_⟩
                show nextD E d t _ none = 0
                rw [nextD_chain d E htop (by rw [hco]; simp) (by simp; omega)]
                simp [PMF.pure_apply]
            have hlfull : (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP).length = t + 1 := by
              simp; omega
            have hcert2 : Certified d (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP) := by
              rw [List.append_assoc]; exact Certified_hmD d y _
            have hhd2 : hd (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP) = y := by
              rw [List.append_assoc]; exact hd_hmD d y _
            have hdisc' : discD E d t _ D ≠ 0 := hdisc
            unfold discD at hdisc'
            rw [if_neg (by omega), dif_neg (fun ⟨_, _, _, h⟩ => h htop),
              if_pos ⟨htop, hlfull, by rw [hco]; simp⟩, PMF.pure_apply] at hdisc'
            have hD : D = chainD E d (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP) := by
              by_contra hne; exact hdisc' (if_neg hne)
            unfold chainD at hD
            rw [hco] at hD
            simp only [Option.getD_some, odecode_ocode] at hD
            have hDne : D ≠ allD (hmD d y ++ [(ejAt E d (hmD d y), ocode Θ o)] ++
                List.replicate r3.length unifP) := by
              intro hDa
              rw [hDa, disclosed_allD] at hdis
              have := congrArg List.length hdis
              simp [hmD] at this
            cases o with
            | none =>
              rw [if_pos rfl, if_pos ⟨hcert2, by rw [hhd2]; exact hm1⟩] at hD
              refine Or.inr (Or.inr ⟨hmt', htop, ?_, ?_⟩)
              · unfold cMD; rw [hfull]
              · rw [hD]; unfold cMD; rw [hfull]
            | some a =>
              exfalso
              rw [if_neg (by simp)] at hD
              split_ifs at hD with hc
              · apply hC.hJ a _ rfl ⟨t, htop⟩ ⟨θ, mem_St.2 fun w hw => hpos w (by
                  rcases List.mem_append.1 hw with h | h
                  · exact List.mem_append_left _ h
                  · rw [List.mem_singleton] at h
                    exact List.mem_append_right _ (h ▸ List.mem_cons_self))⟩
                have := hc.2.2
                rw [naiveBelief_unifs, hhd2] at this
                exact this
              · exact hDne hD
          ·
            rw [if_neg htop] at hwnext
            have hw1 : w.1 = revE := Option.some.inj (pure_some_ne hwnext)
            have hw2 : w.2 = code θ := by
              have := hpos w (by simp); rw [hw1] at this; exact revE_ne this
            have hweq : w = (revE, code θ) := Prod.ext hw1 hw2
            subst hweq
            have hθ2 : θ ∈ St (hmD d y ++ [((revE : Experiment Θ), code θ)]) :=
              mem_St.2 fun w hw => hpos w (by simp at hw ⊢; tauto)
            have hr30 := stop_after_rev d E (hmD_ne d y) htop hθ2 (by
              left
              unfold need
              rw [hd_hmD]
              have := (Certified_hmD d y [((revE : Experiment Θ), code θ)])
              unfold Certified at this
              rw [hd_hmD] at this
              omega) hr3 (by simp; omega)
            subst hr30
            simp only [List.append_nil] at hdis ⊢
            have hrev : St (hmD d y ++ [((revE : Experiment Θ), code θ)]) = {θ} :=
              St_single_of_revE hθ2
            have hthG : thG E (hmD d y ++ [((revE : Experiment Θ), code θ)]) = θ := by
              have := (thG_spec E ⟨θ, by rw [hrev]; simp⟩).1
              rw [hrev] at this; exact Finset.mem_singleton.1 this
            have hdisc' : discD E d t _ D ≠ 0 := hdisc
            unfold discD at hdisc'
            rw [if_neg (by simp [hmD]), dif_neg, if_neg (fun h' => htop h'.1),
              if_pos ⟨θ, hrev⟩, PMF.pure_apply] at hdisc'
            · have hD : D = revD E d (hmD d y ++ [((revE : Experiment Θ), code θ)]) := by
                by_contra hne; exact hdisc' (if_neg hne)
              unfold revD at hD
              rw [if_pos ⟨Certified_hmD d y _, by rw [hd_hmD]; exact hm1⟩, hd_hmD, hthG] at hD
              split_ifs at hD with hv
              · exfalso
                rw [hD, disclosed_allD] at hdis
                have := congrArg List.length hdis
                simp at this
              · exact Or.inr (Or.inl ⟨hmt', htop, (by first | trivial | rfl | simp), hD, not_lt.1 hv⟩)
            · rintro ⟨x', s', h', -⟩
              have := congrArg List.length h'
              simp [hmD] at this
              omega
      · exfalso
        have hhs : y :: unifP :: r' = [y] ++ List.replicate (1 + r'.length) unifP := by
          conv_lhs => rw [hrep]
          simp [List.replicate_add]
        rw [hhs, nU_unifs (by simp), nU_single] at hnUdis
        omega
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem addRun_step (G : SenderStrategy Θ) (θ : Θ) (t k : ℕ) {h : Hist Θ} {e : Experiment Θ}
    (hn : G.next t h = PMF.pure (some e)) :
    G.addRun θ t (k + 1) h = (e θ).bind fun s => G.addRun θ t k (h ++ [(e, s)]) := by
  simp only [SenderStrategy.addRun, hn, PMF.pure_bind]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (N : ℕ) (Jf : Hist Θ → Θ → Option A → ℝ)
theorem astar_of_obedient {J : Θ → Option A → ℝ} (hJ : LP.Obedient E J) {a : A}
    (hm : 0 < LP.mass J (some a)) : a ∈ E.Astar (fun θ => J θ (some a) / LP.mass J (some a)) := by
  intro a'
  unfold Environment.recvPayoff
  have h := hJ a a'
  have e : ∀ c : A, ∑ θ, J θ (some a) / LP.mass J (some a) * E.ur θ c =
      (∑ θ, J θ (some a) * E.ur θ c) / LP.mass J (some a) := by
    intro c; rw [Finset.sum_div]; congr 1; ext θ; ring
  rw [e, e, div_le_div_iff_of_pos_right hm]
  have : ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') =
      ∑ θ, J θ (some a) * E.ur θ a - ∑ θ, J θ (some a) * E.ur θ a' := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext θ; ring
  linarith
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A)
theorem naiveLik_ej {h : Hist Θ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E (naiveBelief E h))
    (hZ : 0 < ∑ θ, naiveLik E h θ) (o : Option A) (θ : Θ) :
    naiveLik E (h ++ [(ejE J (naiveBelief E h), ocode Θ o)]) θ = (∑ θ, naiveLik E h θ) * J θ o := by
  set Z := ∑ θ, naiveLik E h θ
  rw [Bnd.naiveLik_append, List.map_singleton, List.prod_singleton]
  rcases (naiveLik_nonneg' E h θ).lt_or_eq with hpos | hzero
  · have hb : 0 < naiveBelief E h θ := div_pos hpos hZ
    rw [ejE_apply_ocode hb (hJ.1 θ) (hJ.2.1 θ) o,
      ENNReal.toReal_ofReal (div_nonneg (hJ.1 θ o) hb.le)]
    have hnb : naiveBelief E h θ = naiveLik E h θ / Z := rfl
    rw [hnb]
    field_simp
  · have hb : naiveBelief E h θ = 0 := by
      show naiveLik E h θ / Z = 0; rw [← hzero, zero_div]
    have hJo : J θ o = 0 :=
      le_antisymm (hb ▸ LP.jointSet_bound E hJ θ o) (hJ.1 θ o)
    rw [← hzero, hJo]; ring
theorem naiveBelief_ej {h : Hist Θ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E (naiveBelief E h))
    (hZ : 0 < ∑ θ, naiveLik E h θ) {o : Option A} (hm : 0 < LP.mass J o) :
    naiveBelief E (h ++ [(ejE J (naiveBelief E h), ocode Θ o)]) = fun θ => J θ o / LP.mass J o := by
  funext θ
  show naiveLik E _ θ / ∑ θ', naiveLik E _ θ' = _
  simp only [naiveLik_ej E hJ hZ o]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hZ.ne']
  rfl
theorem le_uBar_of_opt [Nonempty A] {h : Hist Θ} {J : Θ → Option A → ℝ} {v : ℝ}
    (hJ : J ∈ LP.jointSet E (naiveBelief E h))
    (hopt : LP.lpObj E v J = LP.lpVal E v (naiveBelief E h)) (a : A)
    (hS : (St (h ++ [(ejE J (naiveBelief E h), ocode Θ (some a))])).Nonempty) :
    v ≤ E.uBar (naiveBelief E (h ++ [(ejE J (naiveBelief E h), ocode Θ (some a))])) := by
  obtain ⟨θ, hθ⟩ := hS
  have hmem := mem_St.1 hθ
  have hθh : θ ∈ St h := mem_St.2 fun z hz => hmem z (List.mem_append_left _ hz)
  have hZ := sum_naiveLik_pos E ⟨θ, hθh⟩
  have hbθ : 0 < naiveBelief E h θ :=
    div_pos (Infra.naiveLik_pos E _ θ (mem_St.1 hθh)) hZ
  have hej := hmem (ejE J (naiveBelief E h), ocode Θ (some a)) (by simp)
  rw [ejE_apply_ocode hbθ (hJ.1 θ) (hJ.2.1 θ)] at hej
  have hJθ : 0 < J θ (some a) := by
    have h2 : 0 < J θ (some a) / naiveBelief E h θ := by
      by_contra hn; push Not at hn; exact hej (ENNReal.ofReal_eq_zero.2 hn)
    exact (div_pos_iff_of_pos_right hbθ).1 h2
  have hm : 0 < LP.mass J (some a) := lt_of_lt_of_le hJθ
    (Finset.single_le_sum (f := fun θ => J θ (some a)) (fun θ _ => hJ.1 θ (some a))
      (Finset.mem_univ θ))
  rw [naiveBelief_ej E hJ hZ hm]
  have hq : (fun θ => J θ (some a) / LP.mass J (some a)) ∈ stdSimplex ℝ Θ := by
    refine ⟨fun θ => div_nonneg (hJ.1 θ _) hm.le, ?_⟩
    rw [← Finset.sum_div]; exact div_self hm.ne'
  calc v ≤ LP.lpVal E v (fun θ => J θ (some a) / LP.mass J (some a)) := LP.v_le_lpVal E v hq
    _ ≤ LP.val E v (some a) := LP.lpVal_post_le E v hJ hopt hm
    _ = E.us a := rfl
    _ ≤ _ := Infra.us_le_uBar E (astar_of_obedient E hJ.2.2 hm)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A)
theorem stratStep_append' (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      stratStep G t pre (ys ++ zs) = stratStep G t pre ys * stratStep G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [stratStep]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, stratStep, ih]
    rw [show pre ++ [y] ++ ys = pre ++ y :: ys by simp, mul_assoc]
theorem stratStep_hm_tail {t : ℕ} {x : Experiment Θ × ℕ}
    (hU : ∀ j, 1 ≤ j → j < d.m x → nextD E d t ([x] ++ List.replicate j unifP) =
      PMF.pure (some unifE)) :
    ∀ k j, 1 ≤ j → j + k ≤ d.m x →
      stratStep (sigD E d) t ([x] ++ List.replicate j unifP) (List.replicate k unifP) = 1 ∧
        expDevs (sigD E d) t ([x] ++ List.replicate j unifP) (List.replicate k unifP) = [] := by
  intro k
  induction k with
  | zero => intros; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro j hj hjk
    have hn : (sigD E d).next t ([x] ++ List.replicate j unifP) = PMF.pure (some unifE) :=
      hU j hj (by omega)
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega) (by omega)
    have heq : [x] ++ List.replicate j unifP ++ [unifP] = [x] ++ List.replicate (j + 1) unifP := by
      rw [List.replicate_succ', List.append_assoc]
    rw [List.replicate_succ]
    simp only [stratStep, expDevs, heq, h1, h2, hn]
    refine ⟨by simp [unifP, PMF.pure_apply], ?_⟩
    rw [if_neg (by simp [unifP, PMF.pure_apply])]
    rfl
theorem stratStep_hm {t : ℕ} {x : Experiment Θ × ℕ} (hm1 : 1 ≤ d.m x)
    (hU : ∀ j, 1 ≤ j → j < d.m x → nextD E d t ([x] ++ List.replicate j unifP) =
      PMF.pure (some unifE)) :
    stratStep (sigD E d) t [x] (List.replicate (d.m x) unifP) = nextD E d t [x] (some unifE) ∧
      (nextD E d t [x] (some unifE) ≠ 0 →
        expDevs (sigD E d) t [x] (List.replicate (d.m x) unifP) = []) := by
  obtain ⟨k, hk⟩ : ∃ k, d.m x = k + 1 := ⟨d.m x - 1, by omega⟩
  obtain ⟨h1, h2⟩ := stratStep_hm_tail d E hU k 1 le_rfl (by omega)
  rw [hk, List.replicate_succ]
  have heq : [x] ++ [unifP] = [x] ++ List.replicate 1 unifP := rfl
  simp only [stratStep, expDevs]
  rw [heq, h1, h2, mul_one]
  refine ⟨rfl, fun hne => ?_⟩
  rw [if_neg (show (sigD E d).next t [x] (some unifP.1) ≠ 0 from hne)]
  rfl
theorem hmD_length (x : Experiment Θ × ℕ) : (hmD d x).length = d.m x + 1 := by
  simp [hmD]
include E in
theorem not_rev_pair_hmD {x : Experiment Θ × ℕ} (hm1 : 1 ≤ d.m x) (l : Hist Θ) :
    ¬ ∃ y s, hmD d x ++ l = [y, ((revE : Experiment Θ), s)] := by
  rintro ⟨y, s, h⟩
  obtain ⟨k, hk⟩ : ∃ k, d.m x = k + 1 := ⟨d.m x - 1, by omega⟩
  unfold hmD at h
  rw [hk, List.replicate_succ] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact unifE_ne_revE E (congrArg Prod.fst h.2.1)
theorem discD_hmD [Nonempty A] {p : PMF ℕ} (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ}
    (hnr : ¬ Revealed [x]) (hC : CertHyp E d x) :
    discD E d t (hmD d x) = PMF.pure (certD d (hmD d x)) := by
  classical
  have hm1 := hC.hm1
  unfold discD
  rw [if_neg (by rw [hmD_length]; omega),
    dif_neg (fun ⟨y, s, h, _⟩ => not_rev_pair_hmD d E hm1 [] ⟨y, s, by rw [List.append_nil]; exact h⟩),
    if_neg (fun h => by rw [chainOut_hmD] at h; exact h.2.2 rfl),
    if_neg (by rw [Revealed, St_hmD]; exact hnr), argD_hmD d E H hC]
theorem lik_hmD (θ : Θ) (x : Experiment Θ × ℕ) (l : Hist Θ) :
    lik θ (hmD d x ++ l) = lik θ [x] * lik θ l := by
  unfold hmD
  simp [lik, List.map_append, List.prod_append, unifP, unifE, PMF.pure_apply]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] {p : PMF ℕ}
theorem hU_of_ne (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (ht1 : 1 ≤ t) (hn : nextD E d t [x] (some unifE) ≠ 0) :
    1 ≤ d.m x ∧ d.m x ≤ t ∧ ∀ j, 1 ≤ j → j < d.m x →
      nextD E d t ([x] ++ List.replicate j unifP) = PMF.pure (some unifE) := by
  rcases nextD_head d E ht1 hnr hn with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, hm1, hmt, htop⟩
  · exact absurd h (unifE_ne_revE E)
  · exact absurd h.symm (ejE_ne_unifE E _ _)
  · exact ⟨hm1, hmt, fun j hj1 hjm => nextD_unifs d E H hnr hj1 hjm hmt htop⟩
theorem devsQ_mD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x) (hn : nextD E d (d.m x) [x] (some unifE) ≠ 0) :
    devsQ (sigD E d) (d.m x) (hmD d x) (certD d (hmD d x)) = prefDevs (sigD E d) (d.m x) [x] := by
  obtain ⟨hm1, -, hU⟩ := hU_of_ne d E H hnr hC.hm1 hn
  have hpre : prefDevs (sigD E d) (d.m x) (hmD d x) = prefDevs (sigD E d) (d.m x) [x] := by
    rw [show hmD d x = x :: List.replicate (d.m x) unifP by simp [hmD], prefDevs_cons,
      (stratStep_hm d E hm1 hU).2 hn, List.append_nil]
  have hst : stopDevs (sigD E d) (d.m x) (hmD d x) = [] := by
    unfold stopDevs; rw [if_neg (by rw [hmD_length]; omega)]
  have hdc : discDevs (sigD E d) (d.m x) (hmD d x) (certD d (hmD d x)) = [] := by
    unfold discDevs
    rw [if_neg]
    change discD E d _ _ _ ≠ 0
    rw [discD_hmD d E H hnr hC]; simp [PMF.pure_apply]
  unfold devsQ
  rw [hpre, hst, hdc]
  simp
theorem Fd_mD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x) (hn : nextD E d (d.m x) [x] (some unifE) ≠ 0) :
    Fd (sigD E d) (d.m x) (hmD d x) (certD d (hmD d x)) = nextD E d (d.m x) [x] (some unifE) := by
  obtain ⟨hm1, -, hU⟩ := hU_of_ne d E H hnr hC.hm1 hn
  have hcons : hmD d x = x :: List.replicate (d.m x) unifP := by simp [hmD]
  have h1 := Fd_headD d E (r := List.replicate (d.m x) unifP) (D := certD d (hmD d x))
    (by rw [← hcons]; exact devsQ_mD d E H hnr hC hn)
  rw [← hcons] at h1
  rw [h1, (stratStep_hm d E hm1 hU).1, if_neg (by rw [hmD_length]; omega),
    discD_hmD d E H hnr hC]
  simp [PMF.pure_apply]
theorem nextD_hmD_rev {t : ℕ} {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x]) (htop : ¬ IsTop d t)
    (hmt : d.m x + 1 ≤ t) : nextD E d t (hmD d x) = PMF.pure (some revE) := by
  rw [nextD_cert d E (by simpa using Certified_hmD d x []) (by rw [Revealed, St_hmD]; exact hnr)
    (chainOut_hmD d E x) (by rw [hmD_length]; omega), if_neg htop]
include E in
theorem nU_hmD_rev (x : Experiment Θ × ℕ) (θ : Θ) :
    nU (hmD d x ++ [((revE : Experiment Θ), code θ)]) = d.m x := by
  have : ((revE : Experiment Θ), code θ) ≠ unifP := fun h => unifE_ne_revE E (congrArg Prod.fst h).symm
  unfold hmD nU
  simp [this]
theorem nextD_hmD_rev_stop {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ} (hθ : x.1 θ x.2 ≠ 0) :
    nextD E d t (hmD d x ++ [((revE : Experiment Θ), code θ)]) = PMF.pure none := by
  classical
  have hθ' : θ ∈ St (hmD d x ++ [((revE : Experiment Θ), code θ)]) := by
    refine mem_St.2 fun w hw => ?_
    rcases List.mem_append.1 hw with h | h
    · unfold hmD at h
      rcases List.mem_append.1 h with h | h
      · rw [List.mem_singleton.1 h]; exact hθ
      · rw [List.eq_of_mem_replicate h]; simp [unifP, unifE, PMF.pure_apply]
    · rw [List.mem_singleton.1 h]; simp [revE, PMF.pure_apply]
  have hrev : Revealed (hmD d x ++ [((revE : Experiment Θ), code θ)]) :=
    ⟨θ, St_single_of_revE hθ'⟩
  have hneed : need d (hmD d x ++ [((revE : Experiment Θ), code θ)]) = 0 := by
    unfold need; rw [nU_hmD_rev d E, hd_hmD]; omega
  unfold nextD
  split_ifs with h1 h2 h3 <;> first | rfl | omega | skip
  · exfalso
    obtain ⟨htop, hc⟩ := h2
    apply hc
    rw [chainOut_snoc_revD d E]
theorem discD_hmD_rev {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ} (hm1 : 1 ≤ d.m x) (htop : ¬ IsTop d t)
    (hθ : x.1 θ x.2 ≠ 0) (hv : E.uState θ ≤ d.vH x) :
    discD E d t (hmD d x ++ [((revE : Experiment Θ), code θ)]) =
      PMF.pure (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) := by
  classical
  have hθ' : θ ∈ St (hmD d x ++ [((revE : Experiment Θ), code θ)]) := by
    refine mem_St.2 fun w hw => ?_
    rcases List.mem_append.1 hw with h | h
    · unfold hmD at h
      rcases List.mem_append.1 h with h | h
      · rw [List.mem_singleton.1 h]; exact hθ
      · rw [List.eq_of_mem_replicate h]; simp [unifP, unifE, PMF.pure_apply]
    · rw [List.mem_singleton.1 h]; simp [revE, PMF.pure_apply]
  have hS := St_single_of_revE hθ'
  have hthG : thG E (hmD d x ++ [((revE : Experiment Θ), code θ)]) = θ := thG_of_single E hS
  unfold discD
  rw [if_neg (by simp [hmD_length]), dif_neg (fun ⟨y, s, h, _⟩ => not_rev_pair_hmD d E hm1 _ ⟨y, s, h⟩),
    if_neg (fun h => htop h.1), if_pos ⟨θ, hS⟩]
  unfold revD
  rw [if_pos ⟨Certified_hmD d x _, by rw [hd_hmD]; exact hm1⟩, hd_hmD, hthG, if_neg (not_lt.2 hv)]
theorem hmD_rev_cons (x : Experiment Θ × ℕ) (θ : Θ) :
    hmD d x ++ [((revE : Experiment Θ), code θ)] =
      x :: (List.replicate (d.m x) unifP ++ [((revE : Experiment Θ), code θ)]) := by
  simp [hmD]
theorem stratStep_hm_rev (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ}
    (hnr : ¬ Revealed [x]) (htop : ¬ IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) :
    stratStep (sigD E d) t [x] (List.replicate (d.m x) unifP ++ [((revE : Experiment Θ), code θ)]) =
      nextD E d t [x] (some unifE) ∧
    expDevs (sigD E d) t [x] (List.replicate (d.m x) unifP ++ [((revE : Experiment Θ), code θ)]) =
      [] := by
  obtain ⟨hm1, -, hU⟩ := hU_of_ne d E H hnr (by omega) hn
  obtain ⟨h1, h2⟩ := stratStep_hm d E (t := t) hm1 hU
  have hpre : ([x] : Hist Θ) ++ List.replicate (d.m x) unifP = hmD d x := rfl
  have hnx := nextD_hmD_rev d E hnr htop hmt
  refine ⟨?_, ?_⟩
  · rw [stratStep_append', h1, hpre]
    simp only [stratStep]
    show _ * (nextD E d t (hmD d x) _ * 1) = _
    rw [hnx]; simp [PMF.pure_apply]
  · rw [expDevs_append, h2 hn, hpre]
    simp only [expDevs]
    rw [if_neg (show (sigD E d).next t (hmD d x) (some revE) ≠ 0 by
      show nextD E d t (hmD d x) (some revE) ≠ 0
      rw [hnx]; simp [PMF.pure_apply])]
    rfl
theorem devsQ_hmD_rev (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ}
    (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (htop : ¬ IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) (hθ : x.1 θ x.2 ≠ 0) (hv : E.uState θ ≤ d.vH x) :
    devsQ (sigD E d) t (hmD d x ++ [((revE : Experiment Θ), code θ)])
      (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) = prefDevs (sigD E d) t [x] := by
  have hpre : prefDevs (sigD E d) t (hmD d x ++ [((revE : Experiment Θ), code θ)]) =
      prefDevs (sigD E d) t [x] := by
    rw [hmD_rev_cons, prefDevs_cons, (stratStep_hm_rev d E H hnr htop hmt hn).2, List.append_nil]
  have hst : stopDevs (sigD E d) t (hmD d x ++ [((revE : Experiment Θ), code θ)]) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨-, h0⟩
    change nextD E d t _ none = 0 at h0
    rw [nextD_hmD_rev_stop d E hθ] at h0
    simp [PMF.pure_apply] at h0
  have hdc : discDevs (sigD E d) t (hmD d x ++ [((revE : Experiment Θ), code θ)])
      (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) = [] := by
    unfold discDevs
    rw [if_neg]
    change discD E d _ _ _ ≠ 0
    rw [discD_hmD_rev d E hm1 htop hθ hv]; simp [PMF.pure_apply]
  unfold devsQ
  rw [hpre, hst, hdc]
  simp
theorem Fd_hmD_rev (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ}
    (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (htop : ¬ IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) (hθ : x.1 θ x.2 ≠ 0) (hv : E.uState θ ≤ d.vH x) :
    Fd (sigD E d) t (hmD d x ++ [((revE : Experiment Θ), code θ)])
      (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) = nextD E d t [x] (some unifE) := by
  have hdev := devsQ_hmD_rev d E H hnr hm1 htop hmt hn hθ hv
  rw [hmD_rev_cons] at hdev
  have h1 := Fd_headD d E hdev
  rw [← hmD_rev_cons] at h1
  have h2 : (if (hmD d x ++ [((revE : Experiment Θ), code θ)]).length ≤ t then
      nextD E d t (hmD d x ++ [((revE : Experiment Θ), code θ)]) none else 1) = 1 := by
    split_ifs
    · rw [nextD_hmD_rev_stop d E hθ]; simp [PMF.pure_apply]
    · rfl
  rw [h1, (stratStep_hm_rev d E H hnr htop hmt hn).1, h2, discD_hmD_rev d E hm1 htop hθ hv]
  simp [PMF.pure_apply]
theorem lik_hmD_rev (θ : Θ) (x : Experiment Θ × ℕ) :
    lik θ (hmD d x ++ [((revE : Experiment Θ), code θ)]) = lik θ [x] := by
  rw [lik_hmD]; simp [lik, revE, PMF.pure_apply]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] {p : PMF ℕ}
theorem cMD_cons (t : ℕ) (x : Experiment Θ × ℕ) :
    cMD d E t x = x :: (List.replicate (d.m x) unifP ++
      ([(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++ List.replicate (t - d.m x - 1) unifP)) := by
  simp [cMD, hmD]
theorem cMD_length {t : ℕ} {x : Experiment Θ × ℕ} (hmt : d.m x + 1 ≤ t) :
    (cMD d E t x).length = t + 1 := by
  simp [cMD, hmD]; omega
theorem chainOut_hmD_ej (x : Experiment Θ × ℕ) :
    chainOut (ejAt E d) (hmD d x ++ [(ejAt E d (hmD d x), ocode Θ (none : Option A))]) =
      some (ocode Θ (none : Option A)) :=
  chainOut_snoc_ej (ejAt E d) (hmD d x) (hmD_ne d x) _
    (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
theorem chainOut_cMD (t : ℕ) (x : Experiment Θ × ℕ) :
    chainOut (ejAt E d) (cMD d E t x) = some (ocode Θ (none : Option A)) := by
  unfold cMD; rw [chainOut_unifs', chainOut_hmD_ej]
theorem stratStep_cMD (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ}
    (hnr : ¬ Revealed [x]) (htop : IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) :
    stratStep (sigD E d) t [x] (List.replicate (d.m x) unifP ++
      ([(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++ List.replicate (t - d.m x - 1) unifP)) =
      nextD E d t [x] (some unifE) ∧
    expDevs (sigD E d) t [x] (List.replicate (d.m x) unifP ++
      ([(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++ List.replicate (t - d.m x - 1) unifP)) =
      [] := by
  obtain ⟨hm1, -, hU⟩ := hU_of_ne d E H hnr (by omega) hn
  obtain ⟨h1, h2⟩ := stratStep_hm d E (t := t) hm1 hU
  have hpre : ([x] : Hist Θ) ++ List.replicate (d.m x) unifP = hmD d x := rfl
  have hnx : nextD E d t (hmD d x) = PMF.pure (some (ejAt E d (hmD d x))) := by
    rw [nextD_cert d E (by simpa using Certified_hmD d x []) (by rw [Revealed, St_hmD]; exact hnr)
      (chainOut_hmD d E x) (by rw [hmD_length]; omega), if_pos htop]
  obtain ⟨h3, h4⟩ := stratStep_unifsD d E htop (t - d.m x - 1)
    (hmD d x ++ [(ejAt E d (hmD d x), ocode Θ (none : Option A))])
    (by rw [chainOut_hmD_ej]; simp) (by simp [hmD_length]; omega)
  refine ⟨?_, ?_⟩
  · rw [stratStep_append', h1, hpre, stratStep_append', h3]
    simp only [stratStep]
    show _ * (nextD E d t (hmD d x) _ * 1 * 1) = _
    rw [hnx]; simp [PMF.pure_apply]
  · rw [expDevs_append, h2 hn, hpre, expDevs_append, h4]
    simp only [expDevs]
    rw [if_neg (show (sigD E d).next t (hmD d x) (some (ejAt E d (hmD d x))) ≠ 0 by
      show nextD E d t (hmD d x) _ ≠ 0
      rw [hnx]; simp [PMF.pure_apply])]
    rfl
theorem discD_cMD {t : ℕ} {x : Experiment Θ × ℕ} (hm1 : 1 ≤ d.m x) (htop : IsTop d t)
    (hmt : d.m x + 1 ≤ t) :
    discD E d t (cMD d E t x) = PMF.pure (certD d (cMD d E t x)) := by
  classical
  have hrw : cMD d E t x = hmD d x ++ ([(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++
      List.replicate (t - d.m x - 1) unifP) := by simp [cMD]
  unfold discD
  rw [if_neg (by rw [cMD_length d E hmt]; omega),
    dif_neg (fun ⟨y, s, h, _⟩ => not_rev_pair_hmD d E hm1 _ ⟨y, s, by rw [← hrw]; exact h⟩),
    if_pos ⟨htop, cMD_length d E hmt, by rw [chainOut_cMD]; simp⟩]
  unfold chainD
  rw [chainOut_cMD, Option.getD_some, odecode_ocode, if_pos rfl,
    if_pos ⟨by rw [hrw]; exact Certified_hmD d x _, by rw [hrw, hd_hmD]; exact hm1⟩]
theorem devsQ_cMD (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ}
    (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (htop : IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) :
    devsQ (sigD E d) t (cMD d E t x) (certD d (cMD d E t x)) = prefDevs (sigD E d) t [x] := by
  have hpre : prefDevs (sigD E d) t (cMD d E t x) = prefDevs (sigD E d) t [x] := by
    rw [cMD_cons, prefDevs_cons, (stratStep_cMD d E H hnr htop hmt hn).2, List.append_nil]
  have hst : stopDevs (sigD E d) t (cMD d E t x) = [] := by
    unfold stopDevs; rw [if_neg (by rw [cMD_length d E hmt]; omega)]
  have hdc : discDevs (sigD E d) t (cMD d E t x) (certD d (cMD d E t x)) = [] := by
    unfold discDevs
    rw [if_neg]
    change discD E d _ _ _ ≠ 0
    rw [discD_cMD d E hm1 htop hmt]; simp [PMF.pure_apply]
  unfold devsQ
  rw [hpre, hst, hdc]
  simp
theorem Fd_cMD (H : DomHyp E p d) {t : ℕ} {x : Experiment Θ × ℕ}
    (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (htop : IsTop d t) (hmt : d.m x + 1 ≤ t)
    (hn : nextD E d t [x] (some unifE) ≠ 0) :
    Fd (sigD E d) t (cMD d E t x) (certD d (cMD d E t x)) = nextD E d t [x] (some unifE) := by
  have hdev := devsQ_cMD d E H hnr hm1 htop hmt hn
  rw [cMD_cons] at hdev
  have h1 := Fd_headD d E hdev
  rw [← cMD_cons] at h1
  rw [h1, (stratStep_cMD d E H hnr htop hmt hn).1, if_neg (by rw [cMD_length d E hmt]; omega),
    discD_cMD d E hm1 htop hmt]
  simp [PMF.pure_apply]
theorem lik_cMD (θ : Θ) (t : ℕ) (x : Experiment Θ × ℕ) :
    lik θ (cMD d E t x) = lik θ [x] * ejAt E d (hmD d x) θ (ocode Θ (none : Option A)) := by
  unfold cMD
  rw [List.append_assoc, lik_hmD]
  simp [lik, List.map_append, List.prod_append, unifP, unifE, PMF.pure_apply]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem disclosed_certD_hmD (x : Experiment Θ × ℕ) (l : Hist Θ) :
    disclosed (hmD d x ++ l) (certD d (hmD d x ++ l)) = hmD d x := by
  rw [disclosed_certD d (by simp [hmD]) (Certified_hmD d x l), hd_hmD]
  simp [hmD]
theorem discD_hmD_rev_ne {t : ℕ} {x : Experiment Θ × ℕ} {θ : Θ} (hm1 : 1 ≤ d.m x)
    (htop : ¬ IsTop d t) (hθ : x.1 θ x.2 ≠ 0) (hv : d.vH x < E.uState θ) :
    discD E d t (hmD d x ++ [((revE : Experiment Θ), code θ)])
      (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) = 0 := by
  classical
  have hθ' : θ ∈ St (hmD d x ++ [((revE : Experiment Θ), code θ)]) := by
    refine mem_St.2 fun w hw => ?_
    rcases List.mem_append.1 hw with h | h
    · unfold hmD at h
      rcases List.mem_append.1 h with h | h
      · rw [List.mem_singleton.1 h]; exact hθ
      · rw [List.eq_of_mem_replicate h]; simp [unifP, unifE, PMF.pure_apply]
    · rw [List.mem_singleton.1 h]; simp [revE, PMF.pure_apply]
  have hS := St_single_of_revE hθ'
  have hthG : thG E (hmD d x ++ [((revE : Experiment Θ), code θ)]) = θ := thG_of_single E hS
  unfold discD
  rw [if_neg (by simp [hmD_length]), dif_neg (fun ⟨y, s, h, _⟩ => not_rev_pair_hmD d E hm1 _ ⟨y, s, h⟩),
    if_neg (fun h => htop h.1), if_pos ⟨θ, hS⟩]
  unfold revD
  rw [if_pos ⟨Certified_hmD d x _, by rw [hd_hmD]; exact hm1⟩, hd_hmD, hthG, if_pos hv,
    PMF.pure_apply, if_neg]
  intro h
  have h2 := congrArg (disclosed (hmD d x ++ [((revE : Experiment Θ), code θ)])) h
  rw [disclosed_certD_hmD, disclosed_allD] at h2
  have := congrArg List.length h2
  simp at this
open Classical in
noncomputable def hiW (x : Experiment Θ × ℕ) : ENNReal :=
  ∑' t, if t ≤ d.m x ∨ IsTop d t then 0 else p t * nextD E d t [x] (some unifE)
open Classical in
noncomputable def tpW (x : Experiment Θ × ℕ) : ENNReal :=
  ∑' t, if t ≤ d.m x ∨ ¬ IsTop d t then 0 else p t * nextD E d t [x] (some unifE)
open Classical in
noncomputable def WMD (x : Experiment Θ × ℕ) (θ : Θ) : ENNReal :=
  lik θ [x] * (p (d.m x) * nextD E d (d.m x) [x] (some unifE) +
    hiW d E p x * (if E.uState θ ≤ d.vH x then 1 else 0) +
    tpW d E p x * ejAt E d (hmD d x) θ (ocode Θ (none : Option A)))
open Classical in
theorem tsum_hmD (x : Experiment Θ × ℕ) (L c e : ENNReal) :
    ∑' t, (if t < d.m x then 0 else if t = d.m x then
        p (d.m x) * L * nextD E d (d.m x) [x] (some unifE)
      else if IsTop d t then p t * L * (nextD E d t [x] (some unifE) * e)
      else p t * L * (nextD E d t [x] (some unifE) * c)) =
      L * (p (d.m x) * nextD E d (d.m x) [x] (some unifE) + hiW d E p x * c + tpW d E p x * e) := by
  classical
  have hpt : ∀ t, (if t < d.m x then 0 else if t = d.m x then
        p (d.m x) * L * nextD E d (d.m x) [x] (some unifE)
      else if IsTop d t then p t * L * (nextD E d t [x] (some unifE) * e)
      else p t * L * (nextD E d t [x] (some unifE) * c)) =
      L * ((if t = d.m x then p (d.m x) * nextD E d (d.m x) [x] (some unifE) else 0) +
        (if t ≤ d.m x ∨ IsTop d t then 0 else p t * nextD E d t [x] (some unifE)) * c +
        (if t ≤ d.m x ∨ ¬ IsTop d t then 0 else p t * nextD E d t [x] (some unifE)) * e) := by
    intro t
    by_cases h0 : t < d.m x
    · have h1 : t ≠ d.m x := by omega
      have h2 : t ≤ d.m x := by omega
      simp [h0, h1, h2]
    · by_cases h1 : t = d.m x
      · subst h1; simp; ring
      · have h2 : ¬ t ≤ d.m x := by omega
        by_cases h3 : IsTop d t
        · simp [h0, h1, h2, h3]; ring
        · simp [h0, h1, h2, h3]; ring
  rw [tsum_congr hpt, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq,
    ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hiW, tpW]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem S_hmD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x) (θ : Θ) :
    (genLex E p (GD E d) (rankD E)).S
      (recvInfo p (hmD d x) ∩ {P | P.θ = θ} ∩ (genLex E p (GD E d) (rankD E)).cls
        ((rankD E).κ' 0 (prefDevs (GD E d) 0 [x]))) =
      E.prior θ * WMD d E p x θ := by
  classical
  have hm1 := hC.hm1
  set G := GD E d with hG
  set R := rankD E with hR
  rw [genLex_S_theta E p _ R (recvInfo p (hmD d x))
    {q | Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = hmD d x} θ _ ?hX]
  case hX =>
    intro q hpos
    constructor
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩, hd⟩
    · rintro ⟨hF, hd⟩; exact ⟨⟨hF.1, hF.2.1, hF.2.2.1, hpos, hF.2.2.2⟩, hd⟩
  congr 1
  set Z := {q : ℕ × Hist Θ × Finset ℕ | q ∈ {q : ℕ × Hist Θ × Finset ℕ |
          Feas0 p q.1 q.2.1 q.2.2 ∧ disclosed q.2.1 q.2.2 = hmD d x} ∧ Feas0 p q.1 q.2.1 q.2.2 ∧
        R.κ' q.1 (devsQ G q.1 q.2.1 q.2.2) = R.κ' 0 (prefDevs G 0 [x])} with hZ
  by_cases hθ : x.1 θ x.2 = 0
  · have hL : lik θ [x] = 0 := by simp [lik, hθ]
    rw [WMD, hL, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun q => ?_
    by_cases hq : q ∈ Z
    · rw [Set.indicator_of_mem hq]
      obtain ⟨y, r, hy⟩ : ∃ y r, q.2.1 = y :: r := by
        cases hh : q.2.1 with
        | nil => exact absurd hh hq.2.1.2.1
        | cons y r => exact ⟨y, r, rfl⟩
      have hd := hq.1.2
      rw [hy] at hd
      simp only [hmD, List.singleton_append, disclosed, List.cons.injEq] at hd
      rw [hy, hd.1]; simp [lik, hθ]
    · exact Set.indicator_of_notMem hq _
  let i : ℕ → ℕ × Hist Θ × Finset ℕ := fun t =>
    if t ≤ d.m x then (t, hmD d x, certD d (hmD d x))
    else if IsTop d t then (t, cMD d E t x, certD d (cMD d E t x))
    else (t, hmD d x ++ [((revE : Experiment Θ), code θ)],
      certD d (hmD d x ++ [((revE : Experiment Θ), code θ)]))
  have hi1 : ∀ t, (i t).1 = t := by
    intro t
    by_cases h : t ≤ d.m x
    · simp [i, h]
    · by_cases h' : IsTop d t
      · simp [i, h, h']
      · simp [i, h, h']
  have hinj : Function.Injective i := fun a b h => by rw [← hi1 a, ← hi1 b, h]
  have hsupp : Function.support (fun q => Z.indicator
      (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) q) ⊆ Set.range i := by
    intro q hq
    have hq' : q ∈ Z := by
      by_contra hn; exact hq (Set.indicator_of_notMem hn _)
    have hlik : lik θ q.2.1 ≠ 0 := by
      intro h0; apply hq; simp only [Set.indicator_of_mem hq', h0, mul_zero, zero_mul]
    have hpos : ∀ y ∈ q.2.1, y.1 θ y.2 ≠ 0 := by
      by_contra hn; exact hlik (lik_eq_zero hn)
    have hdev : devsQ (sigD E d) q.1 q.2.1 q.2.2 = prefDevs (sigD E d) q.1 [x] := by
      rw [prefDevs_single]; exact R.inj _ _ _ _ hq'.2.2
    rcases classify_hmD d E H hnr hC hq'.2.1 hq'.1.2 hdev hpos with ⟨h1, h2, h3⟩ |
      ⟨h1, h1', h2, h3, -⟩ | ⟨h1, h1', h2, h3⟩
    · exact ⟨q.1, by simp only [i, if_pos (show q.1 ≤ d.m x by omega)]; ext <;> simp [h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show ¬ q.1 ≤ d.m x by omega), if_neg h1']
                     ext <;> simp [h2, h3]⟩
    · exact ⟨q.1, by simp only [i, if_neg (show ¬ q.1 ≤ d.m x by omega), if_pos h1']
                     ext <;> simp [h2, h3]⟩
  rw [← Function.Injective.tsum_eq hinj hsupp]
  have hnotZ : ∀ {t : ℕ} {r : Hist Θ} {D : Finset ℕ},
      expDevs (sigD E d) t [x] r ≠ [] ∨ discDevs (sigD E d) t (x :: r) D ≠ [] →
      (t, x :: r, D) ∉ Z := by
    intro t r D h hm
    have hdev : devsQ (sigD E d) t (x :: r) D = prefDevs (sigD E d) t [x] := by
      rw [prefDevs_single]; exact R.inj _ _ _ _ hm.2.2
    obtain ⟨h1, -, h3⟩ := expDevs_of_head d E hdev
    rcases h with h | h
    · exact h h1
    · exact h h3
  have hcons : hmD d x = x :: List.replicate (d.m x) unifP := by simp [hmD]
  have hval : ∀ t, Z.indicator (fun q => p q.1 * lik θ q.2.1 * Fd G q.1 q.2.1 q.2.2) (i t) =
      if t < d.m x then 0 else if t = d.m x then
        p (d.m x) * lik θ [x] * nextD E d (d.m x) [x] (some unifE)
      else if IsTop d t then
        p t * lik θ [x] * (nextD E d t [x] (some unifE) *
          ejAt E d (hmD d x) θ (ocode Θ (none : Option A)))
      else p t * lik θ [x] * (nextD E d t [x] (some unifE) *
        (if E.uState θ ≤ d.vH x then 1 else 0)) := by
    intro t
    by_cases hlt : t < d.m x
    · simp only [i, if_pos hlt.le, if_pos hlt]
      refine Set.indicator_of_notMem (fun h => ?_) _
      have := h.2.1.2.2.1
      simp only [hmD_length] at this; omega
    by_cases heq : t = d.m x
    · subst heq
      simp only [i, if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl]
      by_cases hp : p (d.m x) = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      by_cases hn : nextD E d (d.m x) [x] (some unifE) = 0
      · rw [hn, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rw [hcons]
        refine hnotZ (Or.inl ?_)
        obtain ⟨k, hk⟩ : ∃ k, d.m x = k + 1 := ⟨d.m x - 1, by omega⟩
        rw [hk, List.replicate_succ]
        simp only [expDevs]
        rw [if_pos (show (sigD E d).next (k + 1) [x] (some unifP.1) = 0 by rw [← hk]; exact hn)]
        simp
      have hF : Feas0 p (d.m x) (hmD d x) (certD d (hmD d x)) :=
        ⟨hp, hmD_ne d x, by rw [hmD_length], by
          have := certD_sub d (hmD d x); unfold allD at this; exact this⟩
      rw [Set.indicator_of_mem (show (d.m x, hmD d x, certD d (hmD d x)) ∈ Z from
        ⟨⟨hF, by simpa using disclosed_certD_hmD d x []⟩, hF, by
        show R.κ' _ (devsQ G _ (hmD d x) _) = _
        rw [devsQ_mD d E H hnr hC hn, prefDevs_single]
        exact R.share _ 0 _ (prefDevs_single_pos _ 0 x)⟩)]
      rw [show Fd G _ (hmD d x) _ = _ from Fd_mD d E H hnr hC hn]
      rw [show lik θ (hmD d x) = lik θ [x] by
        have := lik_hmD d θ x []; rw [List.append_nil] at this; rw [this]; simp [lik]]
      rw [if_pos trivial]
    have hmt : d.m x + 1 ≤ t := by omega
    by_cases htop : IsTop d t
    · simp only [i, if_neg (show ¬ t ≤ d.m x by omega), if_neg hlt, if_neg heq, if_pos htop]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      by_cases hn : nextD E d t [x] (some unifE) = 0
      · rw [hn, zero_mul, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rw [cMD_cons]
        refine hnotZ (Or.inl ?_)
        obtain ⟨k, hk⟩ : ∃ k, d.m x = k + 1 := ⟨d.m x - 1, by omega⟩
        rw [hk, List.replicate_succ]
        simp only [List.cons_append, expDevs]
        rw [if_pos (show (sigD E d).next t [x] (some unifP.1) = 0 from hn)]
        simp
      have hF : Feas0 p t (cMD d E t x) (certD d (cMD d E t x)) :=
        ⟨hp, by simp [cMD], by rw [cMD_length d E hmt], by
          rw [cMD_length d E hmt]; have := certD_sub d (cMD d E t x); unfold allD at this
          rw [cMD_length d E hmt] at this; exact this⟩
      rw [Set.indicator_of_mem (show (t, cMD d E t x, certD d (cMD d E t x)) ∈ Z from
        ⟨⟨hF, by
          show disclosed (cMD d E t x) (certD d (cMD d E t x)) = hmD d x
          have : cMD d E t x = hmD d x ++ ([(ejAt E d (hmD d x), ocode Θ (none : Option A))] ++
            List.replicate (t - d.m x - 1) unifP) := by simp [cMD]
          rw [this]; exact disclosed_certD_hmD d x _⟩, hF, by
        show R.κ' t (devsQ G t (cMD d E t x) _) = _
        rw [devsQ_cMD d E H hnr hm1 htop hmt hn, prefDevs_single]
        exact R.share t 0 _ (prefDevs_single_pos _ 0 x)⟩)]
      rw [show Fd G t (cMD d E t x) _ = _ from Fd_cMD d E H hnr hm1 htop hmt hn, lik_cMD]
      ring
    · simp only [i, if_neg (show ¬ t ≤ d.m x by omega), if_neg hlt, if_neg heq, if_neg htop]
      by_cases hp : p t = 0
      · rw [hp, zero_mul, zero_mul]; exact Set.indicator_of_notMem (fun h => h.2.1.1 hp) _
      by_cases hn : nextD E d t [x] (some unifE) = 0
      · rw [hn, zero_mul, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rw [hmD_rev_cons]
        refine hnotZ (Or.inl ?_)
        obtain ⟨k, hk⟩ : ∃ k, d.m x = k + 1 := ⟨d.m x - 1, by omega⟩
        rw [hk, List.replicate_succ]
        simp only [List.cons_append, expDevs]
        rw [if_pos (show (sigD E d).next t [x] (some unifP.1) = 0 from hn)]
        simp
      have hlen : (hmD d x ++ [((revE : Experiment Θ), code θ)]).length = d.m x + 2 := by
        simp [hmD_length]
      have hF : Feas0 p t (hmD d x ++ [((revE : Experiment Θ), code θ)])
          (certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) :=
        ⟨hp, by simp, by rw [hlen]; omega, by
          have := certD_sub d (hmD d x ++ [((revE : Experiment Θ), code θ)]); exact this⟩
      by_cases hv : E.uState θ ≤ d.vH x
      · rw [if_pos hv, mul_one]
        rw [Set.indicator_of_mem (show (t, hmD d x ++ [((revE : Experiment Θ), code θ)],
            certD d (hmD d x ++ [((revE : Experiment Θ), code θ)])) ∈ Z from
          ⟨⟨hF, disclosed_certD_hmD d x _⟩, hF, by
          show R.κ' t (devsQ G t _ _) = _
          rw [devsQ_hmD_rev d E H hnr hm1 htop hmt hn hθ hv, prefDevs_single]
          exact R.share t 0 _ (prefDevs_single_pos _ 0 x)⟩)]
        rw [show Fd G t _ _ = _ from Fd_hmD_rev d E H hnr hm1 htop hmt hn hθ hv, lik_hmD_rev]
      · rw [if_neg hv, mul_zero, mul_zero]
        refine Set.indicator_of_notMem ?_ _
        rw [hmD_rev_cons]
        refine hnotZ (Or.inr ?_)
        unfold discDevs
        rw [if_pos]
        · simp
        · change discD E d t _ _ = 0
          rw [← hmD_rev_cons]
          exact discD_hmD_rev_ne d E hm1 htop hθ (not_le.1 hv)
  rw [tsum_congr hval, tsum_hmD d E p x]
  rfl
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem devs_head_gen {x : Experiment Θ × ℕ} {l : Hist Θ} {P : Play Θ}
    (hP : P ∈ recvInfo p (x :: l)) :
    ∃ l', devs (GD E d) P = prefDevs (GD E d) 0 [x] ++ l' := by
  obtain ⟨y, r, hy⟩ : ∃ y r, P.hs = y :: r := by
    cases hh : P.hs with
    | nil => exact absurd hh hP.1.2.1
    | cons y r => exact ⟨y, r, rfl⟩
  have hd := hP.2
  rw [hy] at hd
  simp only [disclosed, List.cons.injEq] at hd
  rw [hd.1] at hy
  refine ⟨expDevs (GD E d) P.t [x] r ++ stopDevs (GD E d) P.t P.hs ++
    discDevs (GD E d) P.t P.hs P.D, ?_⟩
  rw [devs, hy, prefDevs_cons, prefDevs_single]
  simp only [List.append_assoc]
theorem recvBelief_hmD (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x)
    (hW : ∑ θ, E.prior θ * WMD d E p x θ ≠ 0) (θ : Θ) :
    recvBelief (νD E p d) p (hmD d x) θ =
      ((E.prior θ * WMD d E p x θ) / ∑ θ', E.prior θ' * WMD d E p x θ').toReal := by
  set G := GD E d with hG
  set R := rankD E
  set L := genLex E p G R
  have hS := S_hmD d E p H hnr hC
  refine L.recvBelief_eq E.prior (hmD d x) (R.κ' 0 (prefDevs G 0 [x])) ?hk ?hmin
    (WMD d E p x) (fun θ => hS θ) θ
  case hk =>
    obtain ⟨θ1, -, hθ1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
    have hθ1' : L.S (recvInfo p (hmD d x) ∩ {P | P.θ = θ1} ∩
        L.cls (R.κ' 0 (prefDevs G 0 [x]))) ≠ 0 := by
      rw [hS θ1]; exact hθ1
    obtain ⟨P, hP, -⟩ := LexData_exists_of_S_ne L hθ1'
    exact ⟨P, hP.1.1, hP.2.2⟩
  case hmin =>
    intro P hP
    have hP' : P ∈ recvInfo p (x :: List.replicate (d.m x) unifP) := by
      simpa [hmD] using hP
    obtain ⟨l, hl⟩ := devs_head_gen d E p hP'
    show R.κ' 0 _ ≤ R.κ' P.t (devs G P)
    rw [hl, R.share 0 P.t _ (prefDevs_single_pos _ 0 x)]
    rcases eq_or_ne l [] with h0 | h0
    · rw [h0, List.append_nil]
    · exact (R.mono _ _ _ h0).le
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
structure IdHyp : Prop where
  hτ : ∀ t, p t ≠ 0 → ¬ IsTop d t → ∃ τ, p τ ≠ 0 ∧ t + 1 ≤ τ
  hHead : ∀ x, (recvInfo p [x]).Nonempty → recvValue E (αD E p d) [x] = d.vL x
  hHM : ∀ x, 1 ≤ d.m x → (recvInfo p (hmD d x)).Nonempty →
    E.uBar (recvBelief (νD E p d) p (hmD d x)) = d.vH x
theorem uBar_ite (θs : Θ) : E.uBar (fun θ : Θ => if θ = θs then (1 : ℝ) else 0) = E.uState θs := by
  rw [pi_single_eq]; rfl
theorem value_id (H : DomHyp E p d) (I : IdHyp d E p) {S : Hist Θ} (hne : (recvInfo p S).Nonempty) :
    recvValue E (αD E p d) S = RtD E d S := by
  classical
  obtain ⟨P, hF, hdS⟩ := hne
  have hne' : (recvInfo p S).Nonempty := ⟨P, hF, hdS⟩
  have hlenS : S.length ≤ P.hs.length := by rw [← hdS]; exact disclosed_length_le _ _
  have hlenP := hF.2.2.1
  obtain ⟨x, g, rfl⟩ : ∃ x g, S = x :: g := by
    cases S with
    | nil =>
      exfalso
      cases hh : P.hs with
      | nil => exact hF.2.1 hh
      | cons y r => rw [hh] at hdS; simp [disclosed] at hdS
    | cons x g => exact ⟨x, g, rfl⟩
  by_cases h1 : (x :: g).length ≤ 1
  · have hg : g = [] := by simpa using h1
    subst hg
    rw [I.hHead x hne']
    unfold RtD; rw [if_pos h1]; rfl
  rw [recvValue_αD E p d (by omega)]
  by_cases h2 : 1 ≤ d.m (hd (x :: g)) ∧ (x :: g).tail = List.replicate (d.m (hd (x :: g))) unifP
  · have hS : x :: g = hmD d x := by
      simp only [List.tail_cons, hd_cons] at h2; simp [hmD, h2.2]
    have hv := I.hHM x h2.1 (by rw [← hS]; exact hne')
    rw [hS, hv]
    unfold RtD
    rw [← hS, if_neg h1, if_pos h2]; rfl
  by_cases h3 : Revealed (x :: g)
  · obtain ⟨θ, hθ⟩ := h3
    rw [recvBelief_revealed E p d hne' hθ]
    unfold RtD
    rw [if_neg h1, if_neg h2, if_pos ⟨θ, hθ⟩, thG_of_single E hθ]; rfl
  by_cases h4 : d.Ntop = some ((x :: g).length - 1)
  · have hmax := H.hmax _ h4
    have := recvValue_full E p d hmax (by simp) (by omega) hne'
    rw [recvValue_αD E p d (by omega)] at this
    rw [this]
    unfold RtD
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  · have hns : ¬ Special d (x :: g) := by
      rintro (h | h | h | h)
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
    have hτ : ∃ τ, p τ ≠ 0 ∧ (x :: g).length ≤ τ := by
      by_cases hl : (x :: g).length ≤ P.t
      · exact ⟨P.t, hF.1, hl⟩
      · have hlt : (x :: g).length = P.t + 1 := by omega
        have htop : ¬ IsTop d P.t := by
          intro ht; apply h4; rw [ht, hlt]; rfl
        obtain ⟨τ, hpτ, hτ⟩ := I.hτ P.t hF.1 htop
        exact ⟨τ, hpτ, by omega⟩
    have hb : recvBelief (νD E p d) p (x :: g) = fun θ => if θ = thG E (x :: g) then 1 else 0 :=
      funext fun θ => recvBelief_partialD d E p H hns hne' hτ θ
    rw [hb, uBar_ite]
    unfold RtD
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A]
def IsHM (S : Hist Θ) : Prop := 1 ≤ d.m (hd S) ∧ S.tail = List.replicate (d.m (hd S)) unifP
theorem disclosed_hd (hs : Hist Θ) (D : Finset ℕ) : hd (disclosed hs D) = hd hs := by
  cases hs with
  | nil => rfl
  | cons x r => rfl
theorem RtD_le_lpVal {hs : Hist Θ} (hS : (St hs).Nonempty)
    (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1) {v : ℝ} (hv : d.vL (hd hs) ≤ v)
    (D : Finset ℕ) (hnot : ¬ IsHM d (disclosed hs D)) :
    RtD E d (disclosed hs D) ≤ LP.lpVal E v (naiveBelief E hs) := by
  classical
  set q := naiveBelief E hs
  have hq := naiveBelief_simplex' E hS
  have hdl := disclosed_length_le hs D
  have hSR : (St (disclosed hs D)).Nonempty := hS.mono (St_disclosed _ D)
  have hpart : E.uState (thG E (disclosed hs D)) ≤ LP.lpVal E v q := by
    calc E.uState (thG E (disclosed hs D))
        = ∑ θ, q θ * E.uState (thG E (disclosed hs D)) := by
          rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ ∑ θ, q θ * max (E.uState θ) v := by
          refine Finset.sum_le_sum fun θ _ => ?_
          by_cases hθ : q θ = 0
          · simp [hθ]
          refine mul_le_mul_of_nonneg_left ((thG_le E hSR ?_).trans (le_max_left _ _)) (hq.1 θ)
          exact St_disclosed _ D (mem_St_of_naiveBelief E hθ)
      _ ≤ LP.lpVal E v q := LP.sum_max_le_lpVal E _ hq
  unfold RtD
  split_ifs with h1 h2 h3 h4
  · rw [disclosed_hd]; exact hv.trans (LP.v_le_lpVal E _ hq)
  · exact absurd h2 hnot
  · exact hpart
  · have hl := hlenTop _ h4
    have hfull := disclosed_full (show (disclosed hs D).length = hs.length by omega)
    rw [hfull]
    exact LP.uBar_le_lpVal E _ hq
  · exact hpart
theorem certified_of_IsHM {hs : Hist Θ} {D : Finset ℕ} (h : IsHM d (disclosed hs D)) :
    Certified d hs := by
  have h1 := nU_disclosed_le hs D
  unfold Certified
  rw [← disclosed_hd hs D]
  have : nU (disclosed hs D) = d.m (hd (disclosed hs D)) := by
    unfold nU; rw [h.2]
    simp
  omega
theorem RtD_IsHM {S : Hist Θ} (h : IsHM d S) : RtD E d S = d.vH (hd S) := by
  classical
  unfold RtD
  have hl : ¬ S.length ≤ 1 := by
    have h1 := h.1
    have h2 := congrArg List.length h.2
    rw [List.length_replicate, List.length_tail] at h2
    omega
  rw [if_neg hl]
  exact if_pos h
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A]
theorem argD_max (hs : Hist Θ) (D : Finset ℕ) :
    RtD E d (disclosed hs D) ≤ RtD E d (disclosed hs (argD E d hs)) := by
  classical
  rw [disclosed_inter]
  have hD : D ∩ Finset.Icc 1 (hs.length - 1) ∈ (allD hs).powerset :=
    Finset.mem_powerset.2 Finset.inter_subset_right
  unfold argD
  split_ifs with h1 h2
  · exact h1.2 _ hD
  · exact h2 _ hD
  · exact (Classical.choose_spec ((allD hs).powerset.exists_max_image
      (fun D => RtD E d (disclosed hs D)) ⟨∅, Finset.empty_mem_powerset _⟩)).2 _ hD
theorem RtD_revealed {S : Hist Θ} (hl : ¬ S.length ≤ 1) (hn : ¬ IsHM d S) {θ : Θ}
    (hθ : St S = {θ}) : RtD E d S = E.uState θ := by
  classical
  unfold IsHM at hn
  unfold RtD
  rw [if_neg hl, if_neg hn, if_pos ⟨θ, hθ⟩, thG_of_single E hθ]
theorem not_IsHM_of_revealed (hmRev : ∀ x, 1 ≤ d.m x → ¬ Revealed [x]) {S : Hist Θ}
    (hS : Revealed S) : ¬ IsHM d S := by
  intro h
  apply hmRev (hd S) h.1
  have : S = hmD d (hd S) := by
    cases S with
    | nil =>
      obtain ⟨h1, h2⟩ := h
      have := congrArg List.length h2
      simp only [List.tail_nil, List.length_nil, List.length_replicate] at this
      omega
    | cons x r =>
      have h2 := h.2
      simp only [List.tail_cons, hd_cons] at h2
      simp [hmD, hd_cons, h2]
  rw [this, Revealed, St_hmD] at hS
  exact hS
open Classical in
theorem RtD_alt_revealed {hs : Hist Θ} {θ : Θ} (hθ : St hs = {θ})
    (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1) (D : Finset ℕ) :
    RtD E d (disclosed hs D) ≤ max (if IsHM d (disclosed hs D) then d.vH (hd hs) else d.vL (hd hs))
      (E.uState θ) := by
  classical
  have hθS : θ ∈ St (disclosed hs D) := St_disclosed hs D (by rw [hθ]; simp)
  have hSR : (St (disclosed hs D)).Nonempty := ⟨θ, hθS⟩
  by_cases hH : IsHM d (disclosed hs D)
  · rw [RtD_IsHM d E hH, if_pos hH, disclosed_hd]; exact le_max_left _ _
  rw [if_neg hH]
  unfold IsHM at hH
  unfold RtD
  split_ifs with h1 h2 h3
  · rw [disclosed_hd]; exact le_max_left _ _
  · exact (thG_le E hSR hθS).trans (le_max_right _ _)
  · exfalso
    have hl := hlenTop _ h3
    have hdl := disclosed_length_le hs D
    have hfull := disclosed_full (show (disclosed hs D).length = hs.length by omega)
    apply h2; rw [hfull]; exact ⟨θ, hθ⟩
  · exact (thG_le E hSR hθS).trans (le_max_right _ _)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem chainR_spec (ej : Hist Θ → Experiment Θ) : ∀ (l : List (Experiment Θ × ℕ)) (s : ℕ),
    chainR ej l = some s → ∃ k rest, rest ≠ [] ∧
      l = List.replicate k (unifE, 0) ++ (ej rest.reverse, s) :: rest := by
  intro l
  induction l with
  | nil => intro s h; simp [chainR] at h
  | cons y rest ih =>
    intro s h
    simp only [chainR] at h
    split_ifs at h with h1 h2
    · obtain ⟨k, rest', hr, hl⟩ := ih s h
      exact ⟨k + 1, rest', hr, by rw [hl, h1, List.replicate_succ]; rfl⟩
    · obtain rfl := Option.some.inj h
      exact ⟨0, rest, h2.1, by rw [← h2.2]; rfl⟩
theorem chainOut_spec {ej : Hist Θ → Experiment Θ} {hs : Hist Θ} {s : ℕ}
    (h : chainOut ej hs = some s) :
    ∃ h' k, h' ≠ [] ∧ hs = h' ++ [(ej h', s)] ++ List.replicate k (unifE, 0) := by
  obtain ⟨k, rest, hr, hl⟩ := chainR_spec ej hs.reverse s h
  refine ⟨rest.reverse, k, by simpa using hr, ?_⟩
  have := congrArg List.reverse hl
  rw [List.reverse_reverse] at this
  rw [this]
  simp
variable (E : Environment Θ A)
theorem naiveBelief_single_of {h : Hist Θ} {θ : Θ} (hθ : St h = {θ}) :
    naiveBelief E h = Pi.single θ 1 := by
  have hS : (St h).Nonempty := by rw [hθ]; simp
  refine simplex_single ⟨naiveBelief_simplex' E hS, fun θ' h' => ?_⟩
  rw [← hθ]; exact mem_St_of_naiveBelief E h'
variable (N : ℕ) (v0 : Experiment Θ × ℕ → ℝ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A]
open Classical in
noncomputable def vJ (h : Hist Θ) : ℝ :=
  if 1 ≤ d.m (hd h) ∧ ∃ N, d.Ntop = some N ∧ d.m (hd h) ≤ nU h + (N - h.length) then d.vH (hd h)
  else d.vL (hd h)
structure DiscHyp : Prop where
  hc : ∀ x θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1
  hfp1 : ∀ x θ, E.uState θ < d.vL x → d.cL x θ = 1
  hfp0 : ∀ x θ, d.vL x < E.uState θ → d.cL x θ = 0
  hmRev : ∀ x, 1 ≤ d.m x → ¬ Revealed [x]
  hVH : ∀ x, 1 ≤ d.m x → d.vL x ≤ d.vH x
  hJopt : ∀ h, (St h).Nonempty → d.Jf h ∈ LP.jointSet E (naiveBelief E h) ∧
    LP.lpObj E (vJ d h) (d.Jf h) = LP.lpVal E (vJ d h) (naiveBelief E h)
theorem vL_le_vJ (Hd : DiscHyp d E) (h : Hist Θ) : d.vL (hd h) ≤ vJ d h := by
  classical
  unfold vJ
  split_ifs with hc
  · exact Hd.hVH _ hc.1
  · exact le_rfl
theorem vJ_le_vH (Hd : DiscHyp d E) {h : Hist Θ} (hm : 1 ≤ d.m (hd h)) : vJ d h ≤ d.vH (hd h) := by
  classical
  unfold vJ
  split_ifs
  · exact le_rfl
  · exact Hd.hVH _ hm
theorem chain_post {h : Hist Θ} {o : Option A} (hJ : d.Jf h ∈ LP.jointSet E (naiveBelief E h))
    {θ : Θ} (hθ : θ ∈ St (h ++ [(ejAt E d h, ocode Θ o)])) :
    0 < LP.mass (d.Jf h) o ∧
      naiveBelief E (h ++ [(ejAt E d h, ocode Θ o)]) = fun θ => d.Jf h θ o / LP.mass (d.Jf h) o := by
  have hmem := mem_St.1 hθ
  have hθh : θ ∈ St h := mem_St.2 fun z hz => hmem z (List.mem_append_left _ hz)
  have hZ := sum_naiveLik_pos E ⟨θ, hθh⟩
  have hbθ : 0 < naiveBelief E h θ :=
    div_pos (Infra.naiveLik_pos E _ θ (mem_St.1 hθh)) hZ
  have hej := hmem (ejAt E d h, ocode Θ o) (by simp)
  have hej' : ejE (d.Jf h) (naiveBelief E h) θ (ocode Θ o) ≠ 0 := hej
  rw [ejE_apply_ocode hbθ (hJ.1 θ) (hJ.2.1 θ)] at hej'
  have hJθ : 0 < d.Jf h θ o := by
    have h2 : 0 < d.Jf h θ o / naiveBelief E h θ := by
      by_contra hn; push Not at hn; exact hej' (ENNReal.ofReal_eq_zero.2 hn)
    exact (div_pos_iff_of_pos_right hbθ).1 h2
  have hm : 0 < LP.mass (d.Jf h) o := lt_of_lt_of_le hJθ
    (Finset.single_le_sum (f := fun θ => d.Jf h θ o) (fun θ _ => hJ.1 θ o) (Finset.mem_univ θ))
  exact ⟨hm, naiveBelief_ej E hJ hZ hm⟩
theorem chain_optD (Hd : DiscHyp d E) {t : ℕ} {hs : Hist Θ} (htop : IsTop d t)
    (hl : hs.length = t + 1) {s : ℕ} (hc : chainOut (ejAt E d) hs = some s) {θ : Θ}
    (hθ : θ ∈ St hs) (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1) (D' : Finset ℕ) :
    RtD E d (disclosed hs D') ≤ RtD E d (disclosed hs (chainD E d hs)) := by
  classical
  obtain ⟨h', k, hne', rfl⟩ := chainOut_spec hc
  have hθ1 : θ ∈ St (h' ++ [(ejAt E d h', s)]) :=
    mem_St.2 fun z hz => mem_St.1 hθ z (List.mem_append_left _ hz)
  have hθh : θ ∈ St h' := mem_St.2 fun z hz => mem_St.1 hθ1 z (List.mem_append_left _ hz)
  obtain ⟨o, rfl⟩ : ∃ o : Option A, s = ocode Θ o :=
    ejAt_support E d.Jf (mem_St.1 hθ1 (ejAt E d h', s) (by simp))
  obtain ⟨hJ, hopt⟩ := Hd.hJopt h' ⟨θ, hθh⟩
  obtain ⟨hm, hpost⟩ := chain_post d E hJ hθ1
  have hunif : (unifE, 0) = (unifP : Experiment Θ × ℕ) := rfl
  set hs := h' ++ [(ejAt E d h', ocode Θ o)] ++ List.replicate k (unifE, 0) with hhs
  have hq : naiveBelief E hs = fun θ => d.Jf h' θ o / LP.mass (d.Jf h') o := by
    rw [hhs, hunif, naiveBelief_unifs, hpost]
  have hS : (St hs).Nonempty := ⟨θ, hθ⟩
  have hhd : hd hs = hd h' := by
    rw [hhs, List.append_assoc]; exact hd_append hne' _
  have hlenk : k = t - h'.length := by
    have := congrArg List.length hhs.symm
    simp only [List.length_append, List.length_singleton, List.length_replicate] at this
    omega
  have hnUhs : nU hs = nU h' + k := by
    rw [hhs, hunif, nU_unifs (by simp), nU_snoc hne', if_neg]
    · simp
    · intro he; exact ejE_ne_unifE E _ _ (congrArg Prod.fst he)
  have hcert' : (1 ≤ d.m (hd h') ∧ ∃ N, d.Ntop = some N ∧
      d.m (hd h') ≤ nU h' + (N - h'.length)) → Certified d hs ∧ 1 ≤ d.m (hd hs) := by
    rintro ⟨hm1, N, hN, hle⟩
    have hNt : N = t := by rw [htop] at hN; exact (Option.some.inj hN).symm
    subst hNt
    refine ⟨?_, by rw [hhd]; exact hm1⟩
    unfold Certified; rw [hhd, hnUhs, hlenk]; exact hle
  have halt : ∀ D', ¬ IsHM d (disclosed hs D') →
      RtD E d (disclosed hs D') ≤ LP.val E (vJ d h') o := by
    intro D' hn
    refine (RtD_le_lpVal d E hS hlenTop (v := vJ d h') (by rw [hhd]; exact vL_le_vJ d E Hd h') D' hn).trans ?_
    rw [hq]
    exact LP.lpVal_post_le E _ hJ hopt hm
  have hHM : ∀ D', IsHM d (disclosed hs D') → Certified d hs ∧ 1 ≤ d.m (hd hs) ∧
      RtD E d (disclosed hs D') = d.vH (hd hs) := by
    intro D' h
    refine ⟨certified_of_IsHM d h, by rw [← disclosed_hd hs D']; exact h.1, ?_⟩
    rw [RtD_IsHM d E h, disclosed_hd]
  have hnil : hs ≠ [] := by simp [hhs]
  unfold chainD
  rw [show chainOut (ejAt E d) hs = some (ocode Θ o) from hc, Option.getD_some, odecode_ocode]
  cases o with
  | none =>
    rw [if_pos rfl]
    split_ifs with hcm
    · rw [RtD_cert d E hnil hcm.1 hcm.2]
      by_cases h : IsHM d (disclosed hs D')
      · exact ((hHM D' h).2.2).le
      · refine (halt D' h).trans ?_
        show vJ d h' ≤ d.vH (hd hs)
        rw [hhd]; exact vJ_le_vH d E Hd (by rw [← hhd]; exact hcm.2)
    · by_cases h : IsHM d (disclosed hs D')
      · exact absurd ⟨(hHM D' h).1, (hHM D' h).2.1⟩ hcm
      · refine (halt D' h).trans ?_
        show vJ d h' ≤ _
        have hv : vJ d h' = d.vL (hd h') := by
          unfold vJ
          rw [if_neg]
          intro hc1
          exact hcm (hcert' hc1)
        have hdis0 : disclosed hs ∅ = [hd hs] := by
          obtain ⟨y, r, hy⟩ : ∃ y r, hs = y :: r := by
            cases hh : hs with
            | nil => exact absurd hh hnil
            | cons y r => exact ⟨y, r, rfl⟩
          rw [hy, disclosed_empty, hd_cons]
        rw [hv, hdis0]
        unfold RtD
        rw [if_pos (by simp), hd_cons, hhd]
  | some a =>
    rw [if_neg (by simp)]
    have hus : E.us a ≤ E.uBar (naiveBelief E hs) := by
      rw [hq]; exact Infra.us_le_uBar E (astar_of_obedient E hJ.2.2 hm)
    have halt' : ∀ D', ¬ IsHM d (disclosed hs D') → RtD E d (disclosed hs D') ≤
        E.uBar (naiveBelief E hs) := fun D' h => (halt D' h).trans hus
    split_ifs with hcm
    · rw [RtD_cert d E hnil hcm.1 hcm.2.1]
      by_cases h : IsHM d (disclosed hs D')
      · exact ((hHM D' h).2.2).le
      · exact (halt' D' h).trans hcm.2.2.le
    · rw [disclosed_allD]
      have hRt : RtD E d hs = E.uBar (naiveBelief E hs) := by
        have hl1 : ¬ hs.length ≤ 1 := by
          have := List.length_pos_of_ne_nil hne'; simp [hhs]; omega
        have hnHM : ¬ IsHM d hs := by
          rintro ⟨-, h2⟩
          have hmem : (ejAt E d h', ocode Θ (some a)) ∈ hs.tail := by
            obtain ⟨y, r, hy⟩ : ∃ y r, h' = y :: r := by
              cases h' with
              | nil => exact absurd rfl hne'
              | cons y r => exact ⟨y, r, rfl⟩
            rw [hhs, hy]; simp
          rw [h2] at hmem
          exact ejE_ne_unifE E _ _ (congrArg Prod.fst (List.eq_of_mem_replicate hmem))
        by_cases hrv : Revealed hs
        · obtain ⟨θ', hθ'⟩ := hrv
          rw [RtD_revealed d E hl1 hnHM hθ', naiveBelief_single_of E hθ']; rfl
        · unfold RtD
          unfold IsHM at hnHM
          rw [if_neg hl1, if_neg hnHM, if_neg hrv, if_pos (by rw [hl]; exact htop)]
      rw [hRt]
      by_cases h : IsHM d (disclosed hs D')
      · rw [(hHM D' h).2.2]
        by_contra hlt; push Not at hlt
        exact hcm ⟨(hHM D' h).1, (hHM D' h).2.1, hlt⟩
      · exact halt' D' h
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A]
theorem disclosed_pair (x y : Experiment Θ × ℕ) (D : Finset ℕ) :
    disclosed [x, y] D = if 1 ∈ D then [x, y] else [x] := by
  by_cases h : 1 ∈ D <;> simp [disclosed, h]
theorem RtD_single (x : Experiment Θ × ℕ) : RtD E d [x] = d.vL x := by
  unfold RtD; rw [if_pos (by simp)]; rfl
theorem RtD_revpair (x : Experiment Θ × ℕ) {θ : Θ} (hθ : θ ∈ St [x, ((revE : Experiment Θ), code θ)]) :
    RtD E d [x, ((revE : Experiment Θ), code θ)] = E.uState θ := by
  have hS : St [x, ((revE : Experiment Θ), code θ)] = {θ} := by
    have := St_single_of_revE (h := [x]) hθ; simpa using this
  refine RtD_revealed d E (by simp) ?_ hS
  rintro ⟨hm, h2⟩
  obtain ⟨k, hk⟩ : ∃ k, d.m (hd [x, ((revE : Experiment Θ), code θ)]) = k + 1 :=
    ⟨d.m (hd [x, ((revE : Experiment Θ), code θ)]) - 1, by omega⟩
  rw [hk, List.replicate_succ] at h2
  simp only [List.tail_cons, List.cons.injEq] at h2
  exact unifE_ne_revE E (congrArg Prod.fst h2.1).symm
theorem dopt_RtD {p : PMF ℕ} (H : DomHyp E p d) (Hd : DiscHyp d E) {t : ℕ} {hs : Hist Θ}
    (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs) {D : Finset ℕ}
    (hD : discD E d t hs D ≠ 0) (D' : Finset ℕ) :
    RtD E d (disclosed hs D') ≤ RtD E d (disclosed hs D) := by
  classical
  have hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1 := by
    intro N hN
    by_contra hc
    exact hpt (H.hmax N hN t (by omega))
  by_cases h1 : hs.length ≤ 1
  · cases hs with
    | nil => simp [disclosed]
    | cons x r =>
      have hr : r = [] := by simpa using h1
      subst hr
      rw [disclosed_single', disclosed_single']
  by_cases h2 : ∃ x s, hs = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t
  · obtain ⟨x, s, rfl, htop⟩ := h2
    have hs : s = code θ := revE_ne (mem_St.1 hθ ((revE : Experiment Θ), s) (by simp))
    subst hs
    rw [discD_rev d E htop, decode_code] at hD
    have hv := RtD_revpair d E x hθ
    rw [disclosed_pair, disclosed_pair]
    rcases mixD_support hD with rfl | rfl
    ·
      have hc : d.cL x θ ≠ 0 := by
        intro h0; rw [h0, mixD_empty le_rfl zero_le_one] at hD; simp at hD
      have hle : E.uState θ ≤ d.vL x := by
        by_contra hlt; exact hc (Hd.hfp0 x θ (not_le.1 hlt))
      simp only [Finset.notMem_empty, if_false, RtD_single]
      split_ifs
      · rw [hv]; exact hle
      · rw [RtD_single]
    · have hc : d.cL x θ ≠ 1 := by
        intro h0; rw [h0, mixD_one zero_le_one le_rfl] at hD; simp at hD
      have hle : d.vL x ≤ E.uState θ := by
        by_contra hlt; exact hc (Hd.hfp1 x θ (not_le.1 hlt))
      simp only [Finset.mem_singleton, if_true]
      rw [hv]
      split_ifs
      · exact hv.le
      · rw [RtD_single]; exact hle
  unfold discD at hD
  rw [if_neg h1, dif_neg h2] at hD
  split_ifs at hD with h3 h4
  · obtain rfl := pure_ne hD
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h3.2.2
    exact chain_optD d E Hd h3.1 h3.2.1 hs hθ hlenTop D'
  · obtain rfl := pure_ne hD
    obtain ⟨θ', hθ'⟩ := h4
    have hθθ : θ = θ' := by rw [hθ'] at hθ; simpa using hθ
    subst hθθ
    have hthG : thG E hs = θ := thG_of_single E hθ'
    have hnHM : ¬ IsHM d hs := not_IsHM_of_revealed d Hd.hmRev ⟨θ, hθ'⟩
    have hRt : RtD E d hs = E.uState θ := RtD_revealed d E h1 hnHM hθ'
    have halt := RtD_alt_revealed d E hθ' hlenTop D'
    have hne : hs ≠ [] := by rintro rfl; simp at h1
    unfold revD
    rw [hthG]
    split_ifs with hc hv hv'
    · rw [disclosed_allD, hRt]
      refine halt.trans (max_le ?_ le_rfl)
      split_ifs <;> linarith [Hd.hVH _ hc.2]
    · rw [RtD_cert d E hne hc.1 hc.2]
      refine halt.trans (max_le ?_ (not_lt.1 hv))
      split_ifs
      · exact le_rfl
      · exact Hd.hVH _ hc.2
    · rw [disclosed_allD, hRt]
      refine halt.trans (max_le ?_ le_rfl)
      rw [if_neg (fun h => hc ⟨certified_of_IsHM d h, by rw [← disclosed_hd hs D']; exact h.1⟩)]
      rcases hv' with h | h
      · exact h.le
      · exact h.1.le
    · have hdis0 : disclosed hs ∅ = [hd hs] := by
        cases hs with
        | nil => exact absurd rfl hne
        | cons y r => rw [disclosed_empty]; rfl
      rw [hdis0, RtD_single]
      refine halt.trans (max_le ?_ ?_)
      · rw [if_neg (fun h => hc ⟨certified_of_IsHM d h, by rw [← disclosed_hd hs D']; exact h.1⟩)]
      · push Not at hv'
        exact hv'.1
  · obtain rfl := pure_ne hD
    exact argD_max d E hs D'
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (N : ℕ) (σE : Experiment Θ) (v0 : Experiment Θ × ℕ → ℝ)
  (cc : Experiment Θ × ℕ → Θ → ℝ) (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Bnd
open Play InfraR Unb Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
  [Nonempty A]
variable (E : Environment Θ A) (p : PMF ℕ) (N : ℕ) (σE : Experiment Θ)
  (lx : Experiment Θ × ℕ → PMF A) (cc : Experiment Θ × ℕ → Θ → ℝ)
  (Jf : Hist Θ → Θ → Option A → ℝ) (th0 : Experiment Θ × ℕ → Θ)
variable {E p N σE lx cc Jf th0}
end Bnd
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem recvValue_eq (H : DomHyp E p d) (I : IdHyp d E p) {S : Hist Θ}
    (hne : (recvInfo p S).Nonempty) : recvValue E (αD E p d) S = RtD E d S := by
  exact value_id d E p H I hne
theorem dopt_allD (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E) {t : ℕ} {hs : Hist Θ}
    (hne : hs ≠ []) (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St hs)
    {D : Finset ℕ} (hD : (GD E d).disclose t hs D ≠ 0) (D' : Finset ℕ) :
    recvValue E (αD E p d) (disclosed hs D') ≤ recvValue E (αD E p d) (disclosed hs D) := by
  rw [recvValue_eq d E p H I (recv_nonempty_of p hpt hne hlen hθ D'),
    recvValue_eq d E p H I (recv_nonempty_of p hpt hne hlen hθ D)]
  exact dopt_RtD d E H Hd hpt hlen hθ hD D'
theorem expect_disc_optD (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E) {t : ℕ}
    {hs : Hist Θ} (hne : hs ≠ []) (hpt : p t ≠ 0) (hlen : hs.length ≤ t + 1) {θ : Θ}
    (hθ : θ ∈ St hs) (σs' : SenderStrategy Θ) :
    expect (σs'.contDisc t hs) (recvValue E (αD E p d)) ≤
      expect ((GD E d).contDisc t hs) (recvValue E (αD E p d)) := by
  have h := disc_optimal E (αD E p d) (GD E d) σs' t hs
    (Pi.single θ 1) (fun θ' => by by_cases h : θ' = θ <;> simp [h])
    (fun D hD D' => dopt_allD d E p H I Hd hne hpt hlen hθ hD D')
  simpa [contValueDisc, Pi.single_apply] using h
theorem disc_condD (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (t : ℕ) (hs : Hist Θ) (hS : (senderDiscInfo p t hs).Nonempty) (σs' : SenderStrategy Θ) :
    contValueDisc E σs' (αD E p d) t hs (senderDiscBelief (νD E p d) p t hs) ≤
      contValueDisc E (GD E d) (αD E p d) t hs (senderDiscBelief (νD E p d) p t hs) := by
  unfold contValueDisc
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hb : senderDiscBelief (νD E p d) p t hs θ = 0
  · simp [hb]
  obtain ⟨hpt, hne, hl, hθ⟩ := disc_of_belief (νD_cps E p d) hS hb
  exact mul_le_mul_of_nonneg_left (expect_disc_optD d E p H I Hd hne hpt hl hθ σs')
    ENNReal.toReal_nonneg
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
open Classical in
noncomputable def Gg (m : ℕ) (vH : ℝ) (FA FC : (Θ → ℝ) → ℝ) (t : ℕ) (h : Hist Θ) (μ : Θ → ℝ) : ℝ :=
  if 1 ≤ m ∧ m + 1 ≤ nU h + (t + 1 - h.length) then FA μ
  else if 1 ≤ m ∧ m = nU h + (t + 1 - h.length) then max vH (FC μ) else FC μ
theorem summable_probOut_mul {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ)
    {F : ℕ → ℝ} {C : ℝ} (hF : ∀ s, probOut μ e s ≠ 0 → |F s| ≤ C) :
    Summable fun s => probOut μ e s * F s := by
  refine Summable.of_norm_bounded ((summable_probOut μ e).mul_left C) fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ e s)]
  by_cases h : probOut μ e s = 0
  · rw [h]; simp
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hF s h) (probOut_nonneg hμ e s)
theorem probOut_unifE {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (s : ℕ) :
    probOut μ (unifE : Experiment Θ) s = if s = 0 then 1 else 0 := by
  unfold probOut
  by_cases hs : s = 0
  · subst hs; simp [unifE, PMF.pure_apply, hμ.2]
  · simp [unifE, PMF.pure_apply, hs]
theorem postOf_unifE (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) :
    postOf μ (unifE : Experiment Θ) 0 = μ := by
  funext θ
  unfold postOf
  have : probOut μ (unifE : Experiment Θ) 0 = 1 := by rw [probOut_unifE hμ]; simp
  change μ θ * ((unifE : Experiment Θ) θ 0).toReal / probOut μ unifE 0 = μ θ
  rw [this]; simp [unifE, PMF.pure_apply]
theorem Gg_super {m : ℕ} {vH : ℝ} {FA FC : (Θ → ℝ) → ℝ}
    (hFA : ConcaveOn ℝ (stdSimplex ℝ Θ) FA) (hFC : ConcaveOn ℝ (stdSimplex ℝ Θ) FC) (C : ℝ)
    (hCA : ∀ μ ∈ stdSimplex ℝ Θ, |FA μ| ≤ C) (hCC : ∀ μ ∈ stdSimplex ℝ Θ, |FC μ| ≤ C)
    (hCH : |vH| ≤ C)
    (hAH : ∀ μ ∈ stdSimplex ℝ Θ, vH ≤ FA μ) (hAC : ∀ μ ∈ stdSimplex ℝ Θ, FC μ ≤ FA μ)
    {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hl : h.length < t + 1) {μ : Θ → ℝ}
    (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, probOut μ e s * Gg m vH FA FC t (h ++ [(e, s)]) (postOf μ e s) ≤ Gg m vH FA FC t h μ := by
  classical
  have hlen : ∀ s, (h ++ [(e, s)]).length = h.length + 1 := fun s => by simp
  have hnU : ∀ s, nU (h ++ [(e, s)]) = nU h + (if (e, s) = unifP then 1 else 0) :=
    fun s => nU_snoc hne _
  have hk : ∀ s, t + 1 - (h ++ [(e, s)]).length = t + 1 - h.length - 1 := fun s => by
    rw [hlen]; omega
  have hGb : ∀ s, probOut μ e s ≠ 0 →
      |Gg m vH FA FC t (h ++ [(e, s)]) (postOf μ e s)| ≤ C := by
    intro s hs
    have hp := postOf_simplex hμ hs
    unfold Gg
    split_ifs
    · exact hCA _ hp
    · exact abs_le.2 ⟨(abs_le.1 hCH).1.trans (le_max_left _ _),
        max_le (abs_le.1 hCH).2 (abs_le.1 (hCC _ hp)).2⟩
    · exact hCC _ hp
  have hsum := summable_probOut_mul hμ e hGb
  have hsumA : Summable fun s => probOut μ e s * FA (postOf μ e s) :=
    summable_probOut_mul hμ e fun s hs => hCA _ (postOf_simplex hμ hs)
  have hsumC : Summable fun s => probOut μ e s * FC (postOf μ e s) :=
    summable_probOut_mul hμ e fun s hs => hCC _ (postOf_simplex hμ hs)
  have hJA := concave_jensen hFA C hCA hμ e
  have hJC := concave_jensen hFC C hCC hμ e
  have hpn : ∀ s, 0 ≤ probOut μ e s := probOut_nonneg hμ e
  by_cases hA : 1 ≤ m ∧ m + 1 ≤ nU h + (t + 1 - h.length)
  · rw [show Gg m vH FA FC t h μ = FA μ by unfold Gg; rw [if_pos hA]]
    refine le_trans (Summable.tsum_le_tsum (fun s => ?_) hsum hsumA) hJA
    by_cases hs : probOut μ e s = 0
    · rw [hs, zero_mul, zero_mul]
    have hp := postOf_simplex hμ hs
    refine mul_le_mul_of_nonneg_left ?_ (hpn s)
    unfold Gg
    split_ifs
    · exact le_rfl
    · exact max_le (hAH _ hp) (hAC _ hp)
    · exact hAC _ hp
  by_cases hB : 1 ≤ m ∧ m = nU h + (t + 1 - h.length)
  · rw [show Gg m vH FA FC t h μ = max vH (FC μ) by unfold Gg; rw [if_neg hA, if_pos hB]]
    by_cases he : e = unifE
    · subst he
      have hterm : ∀ s, probOut μ (unifE : Experiment Θ) s *
          Gg m vH FA FC t (h ++ [((unifE : Experiment Θ), s)]) (postOf μ unifE s) =
          if s = 0 then Gg m vH FA FC t (h ++ [((unifE : Experiment Θ), 0)]) μ else 0 := by
        intro s
        rw [probOut_unifE hμ]
        by_cases hs : s = 0
        · subst hs; rw [if_pos rfl, if_pos rfl, one_mul, postOf_unifE μ hμ]
        · rw [if_neg hs, if_neg hs, zero_mul]
      rw [tsum_congr hterm, tsum_ite_eq]
      unfold Gg
      have hn := hnU 0
      have hu : ((unifE : Experiment Θ), 0) = unifP := rfl
      rw [if_pos hu] at hn
      rw [if_neg (by rw [hn, hk 0]; omega), if_pos (by rw [hn, hk 0]; omega)]
    · have hC' : ∀ s, Gg m vH FA FC t (h ++ [(e, s)]) (postOf μ e s) = FC (postOf μ e s) := by
        intro s
        have hn := hnU s
        rw [if_neg (fun h' => he (congrArg Prod.fst h'))] at hn
        unfold Gg
        rw [if_neg (by rw [hn, hk s]; omega), if_neg (by rw [hn, hk s]; omega)]
      simp_rw [hC']
      exact hJC.trans (le_max_right _ _)
  · rw [show Gg m vH FA FC t h μ = FC μ by unfold Gg; rw [if_neg hA, if_neg hB]]
    have hC' : ∀ s, Gg m vH FA FC t (h ++ [(e, s)]) (postOf μ e s) = FC (postOf μ e s) := by
      intro s
      have hn := hnU s
      unfold Gg
      rw [if_neg, if_neg]
      · rintro ⟨h1, h2⟩
        rw [hn, hk s] at h2
        split_ifs at h2 <;> omega
      · rintro ⟨h1, h2⟩
        rw [hn, hk s] at h2
        split_ifs at h2 <;> omega
    simp_rw [hC']
    exact hJC
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem concaveOn_lin (f : Θ → ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ Θ) (fun μ => ∑ θ, μ θ * f θ) := by
  refine ⟨convex_stdSimplex ℝ Θ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun θ _ => by ring
theorem abs_lin_le {f : Θ → ℝ} {C : ℝ} (hf : ∀ θ, |f θ| ≤ C) {μ : Θ → ℝ}
    (hμ : μ ∈ stdSimplex ℝ Θ) : |∑ θ, μ θ * f θ| ≤ C := by
  calc |∑ θ, μ θ * f θ| ≤ ∑ θ, |μ θ * f θ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ θ, μ θ * C := Finset.sum_le_sum fun θ _ => by
        rw [abs_mul, abs_of_nonneg (hμ.1 θ)]; exact mul_le_mul_of_nonneg_left (hf θ) (hμ.1 θ)
    _ = C := by rw [← Finset.sum_mul, hμ.2, one_mul]
theorem lin_le_lin {f g : Θ → ℝ} (hfg : ∀ θ, f θ ≤ g θ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∑ θ, μ θ * f θ ≤ ∑ θ, μ θ * g θ :=
  Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hfg θ) (hμ.1 θ)
theorem const_le_lin {c : ℝ} {g : Θ → ℝ} (hg : ∀ θ, c ≤ g θ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) :
    c ≤ ∑ θ, μ θ * g θ := by
  calc c = ∑ θ, μ θ * c := by rw [← Finset.sum_mul, hμ.2, one_mul]
    _ ≤ _ := lin_le_lin hg hμ
variable [Nonempty A] (E : Environment Θ A)
theorem usBound_nonneg : 0 ≤ usBound E := Finset.sum_nonneg fun a _ => abs_nonneg _
theorem lpVal_mono_v {v v' : ℝ} (hv : v ≤ v') {q : Θ → ℝ} (hq : q ∈ stdSimplex ℝ Θ) :
    LP.lpVal E v q ≤ LP.lpVal E v' q := by
  refine csSup_le ⟨_, _, LP.concealJ_mem E hq.1, rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  refine le_trans ?_ (LP.le_lpVal E hJ)
  unfold LP.lpObj
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ => ?_
  cases o with
  | none => exact mul_le_mul_of_nonneg_left hv (hJ.1 θ none)
  | some a => exact le_rfl
noncomputable def Gn (d : DData Θ A) (x : Experiment Θ × ℕ) : ℕ → Hist Θ → (Θ → ℝ) → ℝ :=
  Gg (d.m x) (d.vH x) (fun μ => ∑ θ, μ θ * max (E.uState θ) (max (d.vL x) (d.vH x)))
    (fun μ => ∑ θ, μ θ * max (E.uState θ) (d.vL x))
noncomputable def Gt (d : DData Θ A) (x : Experiment Θ × ℕ) : ℕ → Hist Θ → (Θ → ℝ) → ℝ :=
  Gg (d.m x) (d.vH x) (LP.lpVal E (d.vH x)) (LP.lpVal E (d.vL x))
noncomputable def CG (d : DData Θ A) (x : Experiment Θ × ℕ) : ℝ := usBound E + |d.vL x| + |d.vH x|
theorem abs_max3 (θ : Θ) (d : DData Θ A) (x : Experiment Θ × ℕ) :
    |max (E.uState θ) (max (d.vL x) (d.vH x))| ≤ CG E d x := by
  have h1 := abs_uState_le E θ
  have h0 := usBound_nonneg E
  unfold CG
  rw [abs_le]
  constructor
  · have := (abs_le.1 h1).1
    have := abs_nonneg (d.vL x); have := abs_nonneg (d.vH x)
    exact le_trans (by linarith) (le_max_left _ _)
  · refine max_le (by linarith [(abs_le.1 h1).2, abs_nonneg (d.vL x), abs_nonneg (d.vH x)])
      (max_le (by linarith [le_abs_self (d.vL x), abs_nonneg (d.vH x), abs_nonneg (usBound E)])
        (by linarith [le_abs_self (d.vH x), abs_nonneg (d.vL x), abs_nonneg (usBound E)]))
theorem abs_max2 (θ : Θ) (d : DData Θ A) (x : Experiment Θ × ℕ) :
    |max (E.uState θ) (d.vL x)| ≤ CG E d x := by
  have h1 := abs_uState_le E θ
  have h0 := usBound_nonneg E
  unfold CG
  rw [abs_le]
  constructor
  · have := (abs_le.1 h1).1
    have := abs_nonneg (d.vL x); have := abs_nonneg (d.vH x)
    exact le_trans (by linarith) (le_max_left _ _)
  · refine max_le (by linarith [(abs_le.1 h1).2, abs_nonneg (d.vL x), abs_nonneg (d.vH x)])
      (by linarith [le_abs_self (d.vL x), abs_nonneg (d.vH x), abs_nonneg (usBound E)])
theorem CG_vH (d : DData Θ A) (x : Experiment Θ × ℕ) : |d.vH x| ≤ CG E d x := by
  unfold CG; linarith [abs_nonneg (d.vL x), abs_nonneg (usBound E), usBound_nonneg E]
theorem Gn_super (d : DData Θ A) (x : Experiment Θ × ℕ) {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length < t + 1) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, probOut μ e s * Gn E d x t (h ++ [(e, s)]) (postOf μ e s) ≤ Gn E d x t h μ :=
  Gg_super (concaveOn_lin _) (concaveOn_lin _) (CG E d x)
    (fun μ hμ => abs_lin_le (fun θ => abs_max3 E θ d x) hμ)
    (fun μ hμ => abs_lin_le (fun θ => abs_max2 E θ d x) hμ) (CG_vH E d x)
    (fun μ hμ => const_le_lin (fun θ => (le_max_right _ _).trans (le_max_right _ _)) hμ)
    (fun μ hμ => lin_le_lin (fun θ => max_le_max le_rfl (le_max_left _ _)) hμ) hne hl hμ e
theorem Gt_super (d : DData Θ A) (x : Experiment Θ × ℕ) (hvLH : d.vL x ≤ d.vH x) {t : ℕ}
    {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length < t + 1) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, probOut μ e s * Gt E d x t (h ++ [(e, s)]) (postOf μ e s) ≤ Gt E d x t h μ :=
  Gg_super (LP.lpVal_concave E _) (LP.lpVal_concave E _) (usBound E + |d.vL x| + |d.vH x|)
    (fun μ hμ => (LP.abs_lpVal_le E _ hμ).trans (by linarith [abs_nonneg (d.vL x)]))
    (fun μ hμ => (LP.abs_lpVal_le E _ hμ).trans (by linarith [abs_nonneg (d.vH x)]))
    (by linarith [abs_nonneg (d.vL x), usBound_nonneg E])
    (fun μ hμ => LP.v_le_lpVal E _ hμ)
    (fun μ hμ => lpVal_mono_v E hvLH hμ) hne hl hμ e
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem Gg_ge_FC {m : ℕ} {vH : ℝ} {FA FC : (Θ → ℝ) → ℝ} (t : ℕ) (h : Hist Θ) {μ : Θ → ℝ}
    (hAC : FC μ ≤ FA μ) : FC μ ≤ Gg m vH FA FC t h μ := by
  unfold Gg
  split_ifs
  · exact hAC
  · exact le_max_right _ _
  · exact le_rfl
theorem Gg_ge_vH {m : ℕ} {vH : ℝ} {FA FC : (Θ → ℝ) → ℝ} {t : ℕ} {h : Hist Θ} {μ : Θ → ℝ}
    (hAH : vH ≤ FA μ) (hc : 1 ≤ m ∧ m ≤ nU h + (t + 1 - h.length)) : vH ≤ Gg m vH FA FC t h μ := by
  unfold Gg
  split_ifs with h1 h2
  · exact hAH
  · exact le_max_left _ _
  · exfalso
    rcases Nat.lt_or_ge m (nU h + (t + 1 - h.length)) with h3 | h3
    · exact h1 ⟨hc.1, h3⟩
    · exact h2 ⟨hc.1, by omega⟩
theorem Gg_abs {m : ℕ} {vH : ℝ} {FA FC : (Θ → ℝ) → ℝ} {C : ℝ} {μ : Θ → ℝ}
    (hA : |FA μ| ≤ C) (hC : |FC μ| ≤ C) (hH : |vH| ≤ C) (t : ℕ) (h : Hist Θ) :
    |Gg m vH FA FC t h μ| ≤ C := by
  unfold Gg
  split_ifs
  · exact hA
  · exact abs_le.2 ⟨(abs_le.1 hH).1.trans (le_max_left _ _), max_le (abs_le.1 hH).2 (abs_le.1 hC).2⟩
  · exact hC
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A)
theorem RtD_le_summax {hs : Hist Θ} (hS : (St hs).Nonempty)
    (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N) (D : Finset ℕ)
    (hnot : ¬ IsHM d (disclosed hs D)) :
    RtD E d (disclosed hs D) ≤ ∑ θ, naiveBelief E hs θ * max (E.uState θ) (d.vL (hd hs)) := by
  classical
  set q := naiveBelief E hs
  have hq := naiveBelief_simplex' E hS
  have hdl := disclosed_length_le hs D
  have hSR : (St (disclosed hs D)).Nonempty := hS.mono (St_disclosed _ D)
  have hpart : E.uState (thG E (disclosed hs D)) ≤ ∑ θ, q θ * max (E.uState θ) (d.vL (hd hs)) := by
    calc E.uState (thG E (disclosed hs D))
        = ∑ θ, q θ * E.uState (thG E (disclosed hs D)) := by
          rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ ∑ θ, q θ * max (E.uState θ) (d.vL (hd hs)) := by
          refine Finset.sum_le_sum fun θ _ => ?_
          by_cases hθ : q θ = 0
          · simp [hθ]
          refine mul_le_mul_of_nonneg_left ((thG_le E hSR ?_).trans (le_max_left _ _)) (hq.1 θ)
          exact St_disclosed _ D (mem_St_of_naiveBelief E hθ)
  unfold RtD
  split_ifs with h1 h2 h3 h4
  · rw [disclosed_hd]; exact const_le_lin (fun θ => le_max_right _ _) hq
  · exact absurd h2 hnot
  · exact hpart
  · have hl := hlenTop _ h4
    omega
  · exact hpart
theorem term_n {t : ℕ} {hs : Hist Θ} (hS : (St hs).Nonempty) (hl : hs.length ≤ t + 1)
    (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N) (D : Finset ℕ) :
    RtD E d (disclosed hs D) ≤ Gn E d (hd hs) t hs (naiveBelief E hs) := by
  have hq := naiveBelief_simplex' E hS
  by_cases hH : IsHM d (disclosed hs D)
  · rw [RtD_IsHM d E hH, disclosed_hd]
    have hc := certified_of_IsHM d hH
    have hm : 1 ≤ d.m (hd hs) := by rw [← disclosed_hd hs D]; exact hH.1
    unfold Gn
    refine Gg_ge_vH (const_le_lin (fun θ => (le_max_right _ _).trans (le_max_right _ _)) hq)
      ⟨hm, by unfold Certified at hc; omega⟩
  · refine (RtD_le_summax d E hS hlenTop D hH).trans ?_
    unfold Gn
    exact Gg_ge_FC (FA := fun μ => ∑ θ, μ θ * max (E.uState θ) (max (d.vL (hd hs)) (d.vH (hd hs))))
      (FC := fun μ => ∑ θ, μ θ * max (E.uState θ) (d.vL (hd hs))) t hs
      (lin_le_lin (fun θ => max_le_max le_rfl (le_max_left _ _)) hq)
theorem term_t (hVH : ∀ x, 1 ≤ d.m x → d.vL x ≤ d.vH x) {t : ℕ} {hs : Hist Θ}
    (hS : (St hs).Nonempty) (hl : hs.length ≤ t + 1)
    (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1) (D : Finset ℕ) :
    RtD E d (disclosed hs D) ≤ Gt E d (hd hs) t hs (naiveBelief E hs) := by
  have hq := naiveBelief_simplex' E hS
  by_cases hH : IsHM d (disclosed hs D)
  · rw [RtD_IsHM d E hH, disclosed_hd]
    have hc := certified_of_IsHM d hH
    have hm : 1 ≤ d.m (hd hs) := by rw [← disclosed_hd hs D]; exact hH.1
    unfold Gt
    exact Gg_ge_vH (LP.v_le_lpVal E _ hq) ⟨hm, by unfold Certified at hc; omega⟩
  · refine (RtD_le_lpVal d E hS hlenTop le_rfl D hH).trans ?_
    unfold Gt
    by_cases hm : 1 ≤ d.m (hd hs)
    · exact Gg_ge_FC t hs (lpVal_mono_v E (hVH _ hm) hq)
    · unfold Gg; rw [if_neg (fun h => hm h.1), if_neg (fun h => hm h.1)]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem adaptive_jensenH (σs : SenderStrategy Θ) (t : ℕ) (h0 : Hist Θ) (L : ℕ)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ)
    (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h0 <+: h' → h'.length < L → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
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
    have hswap : ∑ θ, b θ * ∑' o, (σs.next t h o).toReal * φ θ o =
        ∑' o, (σs.next t h o).toReal * ∑ θ, b θ * φ θ o := by
      simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hφb _))]
      rw [← Summable.tsum_finsetSum fun θ _ =>
        (summable_bdd_pmf _ _ CF (hφb θ)).mul_left (b θ)]
      refine tsum_congr fun o => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [hswap]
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
        have hsw : ∑ θ, b θ * ∑' s, (σ θ s).toReal * Y θ s =
            ∑' s, ∑ θ, b θ * ((σ θ s).toReal * Y θ s) := by
          simp_rw [← Summable.tsum_mul_left _ (summable_bdd_pmf _ _ CF (hYb _))]
          rw [Summable.tsum_finsetSum fun θ _ =>
            (summable_bdd_pmf _ _ CF (hYb θ)).mul_left (b θ)]
        rw [hsw]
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
theorem contValueExp_le_GH (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h <+: h' → h'.length < t + 1 → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, probOut μ e s * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem Gn_abs (x : Experiment Θ × ℕ) (t : ℕ) (h : Hist Θ) {μ : Θ → ℝ}
    (hμ : μ ∈ stdSimplex ℝ Θ) : |Gn E d x t h μ| ≤ CG E d x := by
  unfold Gn
  exact Gg_abs (FA := fun μ => ∑ θ, μ θ * max (E.uState θ) (max (d.vL x) (d.vH x)))
    (FC := fun μ => ∑ θ, μ θ * max (E.uState θ) (d.vL x))
    (abs_lin_le (fun θ => abs_max3 E θ d x) hμ) (abs_lin_le (fun θ => abs_max2 E θ d x) hμ)
    (CG_vH E d x) t h
theorem prefix_ne {h h' : Hist Θ} (hne : h ≠ []) (hp : h <+: h') : h' ≠ [] := by
  rintro rfl; exact hne (List.prefix_nil.1 hp)
theorem dev_le_n (H : DomHyp E p d) (I : IdHyp d E p) {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hl : h.length ≤ t + 1) (hS : (St h).Nonempty)
    (hnt : ∀ N, d.Ntop = some N → t < N) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h (naiveBelief E h) ≤
      Gn E d (hd h) t h (naiveBelief E h) := by
  have hq := naiveBelief_simplex' E hS
  refine contValueExp_le_GH E (αD E p d) σs' t h hl (naiveBelief E h) hq
    (fun θ hθ => mem_St.1 (mem_St_of_naiveBelief E hθ)) (Gn E d (hd h) t) (CG E d (hd h))
    (fun h' μ hμ => Gn_abs d E (hd h) t h' hμ)
    (fun h' hp hl' μ hμ e => Gn_super E d (hd h) (prefix_ne hne hp) hl' hμ e) ?_
  intro ext D hl' ⟨θ, hb, hpos⟩ hpost
  have hθ : θ ∈ St (h ++ ext) := mem_St.2 hpos
  have hZ : ∑ θ, naiveLik E (h ++ ext) θ ≠ 0 := (sum_naiveLik_pos E ⟨θ, hθ⟩).ne'
  rw [postList_naive E ext h hZ, recvValue_eq d E p H I
    (recv_nonempty_of p hpt (by simp [hne]) hl' hθ D)]
  have := term_n d E ⟨θ, hθ⟩ hl' (fun N hN => by have := hnt N hN; omega) D
  rwa [hd_append hne] at this
theorem dev_le_t (H : DomHyp E p d) (I : IdHyp d E p) {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hl : h.length ≤ t + 1) (hS : (St h).Nonempty)
    (hvLH : d.vL (hd h) ≤ d.vH (hd h)) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h (naiveBelief E h) ≤
      Gt E d (hd h) t h (naiveBelief E h) := by
  have hq := naiveBelief_simplex' E hS
  have hlenTop : ∀ N, d.Ntop = some N → t ≤ N := fun N hN => by
    by_contra hc; exact hpt (H.hmax N hN t (by omega))
  refine contValueExp_le_GH E (αD E p d) σs' t h hl (naiveBelief E h) hq
    (fun θ hθ => mem_St.1 (mem_St_of_naiveBelief E hθ)) (Gt E d (hd h) t)
    (usBound E + |d.vL (hd h)| + |d.vH (hd h)|)
    (fun h' μ hμ => by
      unfold Gt
      exact Gg_abs ((LP.abs_lpVal_le E _ hμ).trans (by linarith [abs_nonneg (d.vL (hd h))]))
        ((LP.abs_lpVal_le E _ hμ).trans (by linarith [abs_nonneg (d.vH (hd h))]))
        (by linarith [abs_nonneg (d.vL (hd h)), usBound_nonneg E]) t h')
    (fun h' hp hl' μ hμ e => Gt_super E d (hd h) hvLH (prefix_ne hne hp) hl' hμ e) ?_
  intro ext D hl' ⟨θ, hb, hpos⟩ hpost
  have hθ : θ ∈ St (h ++ ext) := mem_St.2 hpos
  have hZ : ∑ θ, naiveLik E (h ++ ext) θ ≠ 0 := (sum_naiveLik_pos E ⟨θ, hθ⟩).ne'
  rw [postList_naive E ext h hZ, recvValue_eq d E p H I
    (recv_nonempty_of p hpt (by simp [hne]) hl' hθ D)]
  have := term_t d E H.hVH ⟨θ, hθ⟩ hl' (fun N hN => by have := hlenTop N hN; omega) D
  rwa [hd_append hne] at this
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem reach_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) {h hs : Hist Θ}
    (hr : G.addRun θ t 0 h hs ≠ 0) : hs = h := by
  simp only [SenderStrategy.addRun] at hr; exact pure_ne hr
theorem reach_stopN (G : SenderStrategy Θ) (θ : Θ) {t : ℕ} {h hs : Hist Θ}
    (hn : G.next t h = PMF.pure none) (n : ℕ) (hr : G.addRun θ t n h hs ≠ 0) : hs = h := by
  rw [addRun_of_stop G θ t hn n] at hr; exact pure_ne hr
theorem reach_stepN (G : SenderStrategy Θ) (θ : Θ) {t : ℕ} {h hs : Hist Θ} {e : Experiment Θ}
    (hn : G.next t h = PMF.pure (some e)) (n : ℕ) (hr : G.addRun θ t (n + 1) h hs ≠ 0) :
    ∃ s, e θ s ≠ 0 ∧ G.addRun θ t n (h ++ [(e, s)]) hs ≠ 0 := by
  rw [addRun_step G θ t n hn, ← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
  obtain ⟨s, hs1, hs2⟩ := hr
  exact ⟨s, (PMF.mem_support_iff _ _).1 hs1, (PMF.mem_support_iff _ _).1 hs2⟩
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
def TermGood (c : ℝ) (θ : Θ) (t n : ℕ) (h : Hist Θ) : Prop :=
  ∀ hs, (GD E d).addRun θ t n h hs ≠ 0 → ∀ D, discD E d t hs D ≠ 0 → c ≤ RtD E d (disclosed hs D)
theorem expect_ge_of_TermGood (H : DomHyp E p d) (I : IdHyp d E p) {t : ℕ} {h : Hist Θ}
    (hne : h ≠ []) (hpt : p t ≠ 0) (hl : h.length ≤ t + 1) {θ : Θ} (hθ : θ ∈ St h) {c : ℝ}
    (hg : TermGood d E c θ t (t + 1 - h.length) h) :
    c ≤ expect ((GD E d).contExp θ t h) (recvValue E (αD E p d)) := by
  refine le_expect_of_support _ (bdd_recvValue E _) fun h' hh => ?_
  obtain ⟨hs, D, hpre, hlen, hpos, hrun, hD, rfl⟩ := contExp_support _ θ t h hh
  have hθ' : θ ∈ St hs := mem_St.2 (hpos (mem_St.1 hθ))
  rw [recvValue_eq d E p H I (recv_nonempty_of p hpt (prefix_ne hne hpre) (by omega) hθ' D)]
  exact hg hs hrun D hD
theorem TermGood_stop {c : ℝ} {θ : Θ} {t n : ℕ} {h : Hist Θ}
    (hn : nextD E d t h = PMF.pure none ∨ n = 0)
    (hv : ∀ D, discD E d t h D ≠ 0 → c ≤ RtD E d (disclosed h D)) : TermGood d E c θ t n h := by
  intro hs hr D hD
  have : hs = h := by
    rcases hn with hn | rfl
    · exact reach_stopN (GD E d) θ hn n hr
    · exact reach_zero (GD E d) θ t hr
  subst this; exact hv D hD
theorem TermGood_step {c : ℝ} {θ : Θ} {t n : ℕ} {h : Hist Θ} {e : Experiment Θ}
    (hn : nextD E d t h = PMF.pure (some e))
    (hg : ∀ s, e θ s ≠ 0 → TermGood d E c θ t n (h ++ [(e, s)])) :
    TermGood d E c θ t (n + 1) h := by
  intro hs hr D hD
  obtain ⟨s, hs1, hs2⟩ := reach_stepN (GD E d) θ hn n hr
  exact hg s hs1 hs hs2 D hD
open Classical in
theorem disc_val_revealed (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} (htop : ¬ IsTop d t)
    {hs : Hist Θ} (hne : hs ≠ []) {θ : Θ} (hS : St hs = {θ}) {D : Finset ℕ}
    (hD : discD E d t hs D ≠ 0) :
    RtD E d (disclosed hs D) = if Certified d hs ∧ 1 ≤ d.m (hd hs)
      then max (d.vH (hd hs)) (E.uState θ) else max (d.vL (hd hs)) (E.uState θ) := by
  classical
  have hθ : θ ∈ St hs := by rw [hS]; simp
  by_cases h1 : hs.length ≤ 1
  · obtain ⟨x, rfl⟩ : ∃ x, hs = [x] := by
      cases hs with
      | nil => exact absurd rfl hne
      | cons x r => exact ⟨x, by have : r = [] := by simpa using h1
                                 rw [this]⟩
    rw [disclosed_single', RtD_single, if_neg (fun h => Hd.hmRev x h.2 ⟨θ, hS⟩), hd_cons,
      hvrev x θ hS, max_self]
  by_cases h2 : ∃ x s, hs = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t
  · obtain ⟨x, s, rfl, -⟩ := h2
    have hs : s = code θ := revE_ne (mem_St.1 hθ ((revE : Experiment Θ), s) (by simp))
    subst hs
    rw [discD_rev d E htop, decode_code] at hD
    have hnc : ¬ (Certified d [x, ((revE : Experiment Θ), code θ)] ∧
        1 ≤ d.m (hd [x, ((revE : Experiment Θ), code θ)])) := by
      rintro ⟨hc, hm⟩
      unfold Certified at hc
      rw [nU_rev E] at hc; omega
    rw [if_neg hnc, hd_cons, disclosed_pair]
    rcases mixD_support hD with rfl | rfl
    · have hc : d.cL x θ ≠ 0 := by
        intro h0; rw [h0, mixD_empty le_rfl zero_le_one] at hD; simp at hD
      have hle : E.uState θ ≤ d.vL x := by
        by_contra hlt; exact hc (Hd.hfp0 x θ (not_le.1 hlt))
      simp only [Finset.notMem_empty, if_false, RtD_single]
      exact (max_eq_left hle).symm
    · have hc : d.cL x θ ≠ 1 := by
        intro h0; rw [h0, mixD_one zero_le_one le_rfl] at hD; simp at hD
      have hle : d.vL x ≤ E.uState θ := by
        by_contra hlt; exact hc (Hd.hfp1 x θ (not_le.1 hlt))
      simp only [Finset.mem_singleton, if_true]
      rw [RtD_revpair d E x hθ, max_eq_right hle]
  unfold discD at hD
  rw [if_neg h1, dif_neg h2, if_neg (fun h => htop h.1), if_pos ⟨θ, hS⟩] at hD
  obtain rfl := pure_ne hD
  have hthG : thG E hs = θ := thG_of_single E hS
  have hnHM : ¬ IsHM d hs := not_IsHM_of_revealed d Hd.hmRev ⟨θ, hS⟩
  have hRt : RtD E d hs = E.uState θ := RtD_revealed d E h1 hnHM hS
  unfold revD
  rw [hthG]
  split_ifs with hc hv hv'
  · rw [disclosed_allD, hRt, max_eq_right hv.le]
  · rw [RtD_cert d E hne hc.1 hc.2, max_eq_left (not_lt.1 hv)]
  · rw [disclosed_allD, hRt]
    rcases hv' with h | h
    · exact (max_eq_right h.le).symm
    · rw [h.1, max_self]
  · have hdis0 : disclosed hs ∅ = [hd hs] := by
      cases hs with
      | nil => exact absurd rfl hne
      | cons y r => rw [disclosed_empty]; rfl
    rw [hdis0, RtD_single]
    push Not at hv'
    exact (max_eq_left hv'.1).symm
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A)
theorem unifE_out {θ : Θ} {s : ℕ} (h : (unifE : Experiment Θ) θ s ≠ 0) : s = 0 := by
  by_contra hs; exact h (by simp [unifE, PMF.pure_apply, hs])
theorem snoc_unif_eq (h : Hist Θ) : h ++ [((unifE : Experiment Θ), 0)] = h ++ [unifP] := rfl
open Classical in
noncomputable def cval (θ : Θ) (n : ℕ) (h : Hist Θ) : ℝ :=
  if 1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + n then max (d.vH (hd h)) (E.uState θ)
  else max (d.vL (hd h)) (E.uState θ)
theorem tg_rev (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + n = t + 1 → St h = {θ} →
      TermGood d E (cval d E θ n h) θ t n h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hS
    refine TermGood_stop d E (Or.inr rfl) fun D hD => ?_
    rw [disc_val_revealed d E Hd hvrev htop hne hS hD]
    unfold cval Certified
    simp only [add_zero]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · exact le_rfl
  | succ n ih =>
    intro h hne hl hS
    have hthG : thG E h = θ := thG_of_single E hS
    have hnx : nextD E d t h = if 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧
        E.uState θ < d.vH (hd h) then PMF.pure (some unifE) else PMF.pure none := by
      unfold nextD
      rw [if_neg (by omega), if_neg (fun h' => htop h'.1), if_pos ⟨θ, hS⟩, hthG]
    by_cases hc : 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧ E.uState θ < d.vH (hd h)
    · rw [if_pos hc] at hnx
      refine TermGood_step d E hnx fun s hs => ?_
      obtain rfl := unifE_out hs
      rw [snoc_unif_eq]
      have hS' : St (h ++ [unifP]) = {θ} := by rw [St_snoc_unif, hS]
      have := ih (h ++ [unifP]) (by simp) (by simp; omega) hS'
      have hcv : cval d E θ n (h ++ [unifP]) = cval d E θ (n + 1) h := by
        unfold cval
        rw [hd_append hne, nU_snoc_unif hne]
        congr 1
        apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rwa [hcv] at this
    · rw [if_neg hc] at hnx
      refine TermGood_stop d E (Or.inl hnx) fun D hD => ?_
      rw [disc_val_revealed d E Hd hvrev htop hne hS hD]
      unfold cval Certified
      unfold need at hc
      split_ifs with hcd hcert hcert
      · exact le_rfl
      · have hge : d.vH (hd h) ≤ E.uState θ := by
          by_contra hlt; push Not at hlt
          exact hc ⟨by omega, by omega, hlt⟩
        have hLH := Hd.hVH _ hcd.1
        rw [max_eq_right (hLH.trans hge), max_eq_right hge]
      · exact absurd ⟨hcert.2, by omega⟩ hcd
      · exact le_rfl
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A)
open Classical in
theorem nextD_nt {t : ℕ} {h : Hist Θ} (htop : ¬ IsTop d t) (hl : h.length < t + 1)
    (hnr : ¬ Revealed h) :
    nextD E d t h =
      (if need d h = 0 then PMF.pure (some revE)
       else if need d h + 1 ≤ t + 1 - h.length then PMF.pure (some unifE)
       else if need d h = t + 1 - h.length then
         (if h.length = 1 ∧ t = d.m (hd h) then mixRU (d.wI (hd h))
          else if imitVal E d h ≤ d.vH (hd h) then PMF.pure (some unifE)
          else PMF.pure (some revE))
       else PMF.pure (some revE)) := by
  unfold nextD
  rw [if_neg (by omega), if_neg (fun h' => htop h'.1), if_neg hnr, if_neg htop]
include E in
theorem nU_snoc_rev {h : Hist Θ} (hne : h ≠ []) (θ : Θ) :
    nU (h ++ [((revE : Experiment Θ), code θ)]) = nU h := by
  classical
  rw [nU_snoc hne, if_neg]
  · simp
  · intro he; exact unifE_ne_revE E (congrArg Prod.fst he).symm
theorem St_snoc_rev {h : Hist Θ} {θ : Θ} (hθ : θ ∈ St h) :
    St (h ++ [((revE : Experiment Θ), code θ)]) = {θ} := by
  refine St_single_of_revE (mem_St.2 fun w hw => ?_)
  rcases List.mem_append.1 hw with h1 | h1
  · exact mem_St.1 hθ w h1
  · rw [List.mem_singleton.1 h1]; simp [revE, PMF.pure_apply]
theorem tg_revE_step (Hd : DiscHyp d E) (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} {n : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length + (n + 1) = t + 1) (hθ : θ ∈ St h)
    (hn : nextD E d t h = PMF.pure (some revE)) {c : ℝ}
    (hc : c ≤ cval d E θ n (h ++ [((revE : Experiment Θ), code θ)])) :
    TermGood d E c θ t (n + 1) h := by
  refine TermGood_step d E hn fun s hs => ?_
  obtain rfl := revE_ne hs
  have := tg_rev d E Hd hvrev htop n (h ++ [((revE : Experiment Θ), code θ)]) (by simp)
    (by simp; omega) (St_snoc_rev hθ)
  intro hs' hr D hD
  exact hc.trans (this hs' hr D hD)
theorem cval_rev {θ : Θ} {n : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    cval d E θ n (h ++ [((revE : Experiment Θ), code θ)]) = cval d E θ n h := by
  unfold cval; rw [hd_append hne, nU_snoc_rev E hne]
theorem tg_C (Hd : DiscHyp d E) (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} {n : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length + (n + 1) = t + 1) (hθ : θ ∈ St h) (hnr : ¬ Revealed h)
    (hC : ¬ (1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + (n + 1))) :
    TermGood d E (max (d.vL (hd h)) (E.uState θ)) θ t (n + 1) h := by
  classical
  have hn : nextD E d t h = PMF.pure (some revE) := by
    rw [nextD_nt d E htop (by omega) hnr]
    unfold need
    by_cases hm : d.m (hd h) = 0
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine tg_revE_step d E Hd hvrev htop hne hl hθ hn ?_
  rw [cval_rev d E hne]; unfold cval
  rw [if_neg (fun h' => hC ⟨h'.1, by omega⟩)]
theorem tg_A (Hd : DiscHyp d E) (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + (n + 1) = t + 1 → θ ∈ St h → ¬ Revealed h →
      1 ≤ d.m (hd h) → d.m (hd h) + 1 ≤ nU h + (n + 1) →
      TermGood d E (max (d.vH (hd h)) (E.uState θ)) θ t (n + 1) h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hθ hnr hm hA
    have hn : nextD E d t h = PMF.pure (some revE) := by
      rw [nextD_nt d E htop (by omega) hnr]; unfold need; rw [if_pos (by omega)]
    refine tg_revE_step d E Hd hvrev htop hne hl hθ hn ?_
    rw [cval_rev d E hne]; unfold cval; rw [if_pos ⟨hm, by omega⟩]
  | succ n ih =>
    intro h hne hl hθ hnr hm hA
    by_cases h0 : need d h = 0
    · have hn : nextD E d t h = PMF.pure (some revE) := by
        rw [nextD_nt d E htop (by omega) hnr, if_pos h0]
      refine tg_revE_step d E Hd hvrev htop hne hl hθ hn ?_
      rw [cval_rev d E hne]; unfold cval; rw [if_pos ⟨hm, by unfold need at h0; omega⟩]
    · have hn : nextD E d t h = PMF.pure (some unifE) := by
        rw [nextD_nt d E htop (by omega) hnr, if_neg h0, if_pos (by unfold need at h0 ⊢; omega)]
      refine TermGood_step d E hn fun s hs => ?_
      obtain rfl := unifE_out hs
      rw [snoc_unif_eq]
      have := ih (h ++ [unifP]) (by simp) (by simp; omega) (by rwa [St_snoc_unif])
        (by rwa [Revealed, St_snoc_unif]) (by rwa [hd_append hne])
        (by rw [hd_append hne, nU_snoc_unif hne]; omega)
      rwa [hd_append hne] at this
theorem tg_Bu {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + n = t + 1 → θ ∈ St h → ¬ Revealed h →
      1 ≤ d.m (hd h) → d.m (hd h) = nU h + n → imitVal E d h ≤ d.vH (hd h) →
      (1 ≤ n → ¬ (h.length = 1 ∧ t = d.m (hd h))) →
      TermGood d E (d.vH (hd h)) θ t n h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hθ hnr hm hB hI hmix
    refine TermGood_stop d E (Or.inr rfl) fun D hD => ?_
    have hc : Certified d h := by unfold Certified; omega
    have hl2 : ¬ h.length ≤ 1 := by
      intro h1
      obtain ⟨x, rfl⟩ : ∃ x, h = [x] := by
        cases h with
        | nil => exact absurd rfl hne
        | cons x r => exact ⟨x, by have : r = [] := by simpa using h1
                                   rw [this]⟩
      rw [nU_single] at hB; omega
    have hnp : ¬ ∃ x s, h = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t := by
      rintro ⟨x, s, rfl, -⟩
      rw [nU_rev E] at hB; omega
    unfold discD at hD
    rw [if_neg hl2, dif_neg hnp, if_neg (fun h' => htop h'.1), if_neg hnr] at hD
    obtain rfl := pure_ne hD
    rw [← RtD_cert d E hne hc hm]
    exact argD_max d E h _
  | succ n ih =>
    intro h hne hl hθ hnr hm hB hI hmix
    have hn : nextD E d t h = PMF.pure (some unifE) := by
      rw [nextD_nt d E htop (by omega) hnr]
      unfold need
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (hmix (by omega)),
        if_pos hI]
    refine TermGood_step d E hn fun s hs => ?_
    obtain rfl := unifE_out hs
    rw [snoc_unif_eq]
    have hI' : imitVal E d (h ++ [unifP]) = imitVal E d h := by
      unfold imitVal
      rw [hd_append hne, show h ++ [unifP] = h ++ List.replicate 1 unifP from rfl,
        naiveBelief_unifs]
    have := ih (h ++ [unifP]) (by simp) (by simp; omega) (by rwa [St_snoc_unif])
      (by rwa [Revealed, St_snoc_unif]) (by rwa [hd_append hne])
      (by rw [hd_append hne, nU_snoc_unif hne]; omega) (by rw [hI', hd_append hne]; exact hI)
      (fun _ h' => by have h1 := h'.1; simp at h1; exact hne h1)
    rwa [hd_append hne] at this
theorem tg_Brev (Hd : DiscHyp d E) (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {θ : Θ} {n : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length + (n + 1) = t + 1) (hθ : θ ∈ St h) (hnr : ¬ Revealed h)
    (hm : 1 ≤ d.m (hd h)) (hB : d.m (hd h) = nU h + (n + 1)) (hI : d.vH (hd h) < imitVal E d h)
    (hmix : ¬ (h.length = 1 ∧ t = d.m (hd h))) :
    TermGood d E (max (d.vL (hd h)) (E.uState θ)) θ t (n + 1) h := by
  classical
  have hn : nextD E d t h = PMF.pure (some revE) := by
    rw [nextD_nt d E htop (by omega) hnr]
    unfold need
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hmix, if_neg (not_le.2 hI)]
  refine tg_revE_step d E Hd hvrev htop hne hl hθ hn ?_
  rw [cval_rev d E hne]; unfold cval
  rw [if_neg (fun h' => by omega)]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem sum_le_eq (H : DomHyp E p d) (I : IdHyp d E p) {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hl : h.length ≤ t + 1) (hS : (St h).Nonempty) (c : Θ → ℝ)
    (hc : ∀ θ ∈ St h, TermGood d E (c θ) θ t (t + 1 - h.length) h) :
    ∑ θ, naiveBelief E h θ * c θ ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  unfold contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases h0 : naiveBelief E h θ = 0
  · rw [h0, zero_mul, zero_mul]
  · have hθ := mem_St_of_naiveBelief E h0
    exact mul_le_mul_of_nonneg_left
      (expect_ge_of_TermGood d E p H I hne hpt hl hθ (hc θ hθ))
      ((naiveBelief_simplex' E hS).1 θ)
theorem sum_naive_const {h : Hist Θ} (hS : (St h).Nonempty) (c : ℝ) :
    ∑ θ, naiveBelief E h θ * c = c := by
  rw [← Finset.sum_mul, (naiveBelief_simplex' E hS).2, one_mul]
theorem eq_ge_n (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {h : Hist Θ} (hne : h ≠ [])
    (hpt : p t ≠ 0) (hl : h.length ≤ t) (hS : (St h).Nonempty)
    (hmix : ¬ Revealed h → ¬ (h.length = 1 ∧ t = d.m (hd h))) :
    Gn E d (hd h) t h (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, t + 1 - h.length = n + 1 := ⟨t - h.length, by omega⟩
  have hln : h.length + (n + 1) = t + 1 := by omega
  have hsum : ∀ c : Θ → ℝ, (∀ θ ∈ St h, TermGood d E (c θ) θ t (n + 1) h) →
      ∑ θ, naiveBelief E h θ * c θ ≤ contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) :=
    fun c hc => sum_le_eq (d := d) (E := E) (p := p) H I hne hpt (by omega) hS c (by rw [hn]; exact hc)
  unfold Gn Gg
  rw [hn]
  by_cases hr : Revealed h
  · obtain ⟨θ0, h0⟩ := hr
    refine le_trans ?_ (hsum (fun θ => cval d E θ (n + 1) h) fun θ hθ => by
      rw [h0, Finset.mem_singleton] at hθ; subst hθ
      exact tg_rev d E Hd hvrev htop (n + 1) h hne hln h0)
    rw [naiveBelief_single_of E h0]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    unfold cval
    have hvv := Hd.hVH (hd h)
    split_ifs with h1 h2 h3 h4 h5
    · exact max_le (le_max_right _ _) (max_le (by have := hvv h1.1; exact this.trans (le_max_left _ _))
        (le_max_left _ _))
    · omega
    · exact max_le (le_max_left _ _) (max_le (le_max_right _ _)
        (by have := hvv h3.1; exact this.trans (le_max_left _ _)))
    · omega
    · omega
    · exact le_of_eq (max_comm _ _)
  · have hvv := Hd.hVH (hd h)
    by_cases hA : 1 ≤ d.m (hd h) ∧ d.m (hd h) + 1 ≤ nU h + (n + 1)
    · rw [if_pos hA]
      refine le_trans (Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
        (max_le (le_max_right _ _) (max_le ((hvv hA.1).trans (le_max_left _ _)) (le_max_left _ _)))
        ((naiveBelief_simplex' E hS).1 θ)) (hsum (fun θ => max (d.vH (hd h)) (E.uState θ))
        fun θ hθ => tg_A d E Hd hvrev htop n h hne hln hθ hr hA.1 hA.2)
    · rw [if_neg hA]
      by_cases hB : 1 ≤ d.m (hd h) ∧ d.m (hd h) = nU h + (n + 1)
      · rw [if_pos hB]
        by_cases hI : imitVal E d h ≤ d.vH (hd h)
        · have := hsum (fun _ => d.vH (hd h)) fun θ hθ =>
            tg_Bu d E htop (n + 1) h hne hln hθ hr hB.1 hB.2 hI (fun _ => hmix hr)
          rw [sum_naive_const E hS] at this
          exact le_trans (max_le le_rfl hI) this
        · have := hsum (fun θ => max (d.vL (hd h)) (E.uState θ)) fun θ hθ =>
            tg_Brev d E Hd hvrev htop hne hln hθ hr hB.1 hB.2 (not_le.1 hI) (hmix hr)
          refine le_trans ?_ this
          have he : ∑ θ, naiveBelief E h θ * max (E.uState θ) (d.vL (hd h)) = imitVal E d h := rfl
          simp only [max_comm (d.vL (hd h))]
          rw [he]
          exact max_le (not_le.1 hI).le le_rfl
      · rw [if_neg hB]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun θ _ => by rw [max_comm]))
          (hsum (fun θ => max (d.vL (hd h)) (E.uState θ)) fun θ hθ =>
            tg_C d E Hd hvrev htop hne hln hθ hr (fun h' => by
              rcases h' with ⟨h1, h2⟩
              rcases Nat.lt_or_ge (d.m (hd h)) (nU h + (n + 1)) with h3 | h3
              · exact hA ⟨h1, by omega⟩
              · exact hB ⟨h1, by omega⟩))
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem contExp_step_bind (G : SenderStrategy Θ) (θ : Θ) {t n : ℕ} {h : Hist Θ}
    (hl : h.length + (n + 1) = t + 1) {q : PMF (Experiment Θ)}
    (hn : G.next t h = q.map some) :
    G.contExp θ t h =
      q.bind fun e => (e θ).bind fun s => G.contExp θ t (h ++ [(e, s)]) := by
  unfold SenderStrategy.contExp
  have h1 : t + 1 - h.length = n + 1 := by omega
  rw [h1, SenderStrategy.addRun, hn, PMF.bind_bind, PMF.map, PMF.bind_bind]
  congr 1; funext e
  rw [Function.comp_apply, PMF.pure_bind, PMF.bind_bind]
  congr 1; funext s
  have h2 : t + 1 - (h ++ [(e, s)]).length = n := by simp; omega
  rw [h2]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem mixRU_eq (w : ℝ) :
    (mixRU w : PMF (Option (Experiment Θ))) =
      ((bern w).map fun o => if o = 1 then (revE : Experiment Θ) else unifE).map some := by
  unfold mixRU; rw [PMF.map_comp]; congr 1; funext o; simp only [Function.comp]; split_ifs <;> rfl
theorem expect_mix {t n : ℕ} {h : Hist Θ} (hl : h.length + (n + 1) = t + 1) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hn : nextD E d t h = mixRU w) (θ : Θ) {f : Hist Θ → ℝ}
    (hf : Bdd f) :
    expect ((GD E d).contExp θ t h) f =
      w * expect ((revE : Experiment Θ) θ) (fun s =>
            expect ((GD E d).contExp θ t (h ++ [(revE, s)])) f) +
        (1 - w) * expect ((unifE : Experiment Θ) θ) (fun s =>
            expect ((GD E d).contExp θ t (h ++ [(unifE, s)])) f) := by
  rw [contExp_step_bind (GD E d) θ hl (hn.trans (mixRU_eq w)), expect_bind _ _ hf,
    expect_map _ _ (bdd_expect _ hf), expect_bern hw0 hw1]
  simp only [Function.comp, if_neg (show (2 : ℕ) ≠ 1 by decide), if_true]
  rw [expect_bind _ _ hf, expect_bind _ _ hf]
theorem imitVal_snoc_unif {h : Hist Θ} (hne : h ≠ []) :
    imitVal E d (h ++ [unifP]) = imitVal E d h := by
  unfold imitVal
  rw [hd_append hne, show h ++ [unifP] = h ++ List.replicate 1 unifP from rfl, naiveBelief_unifs]
theorem eq_ge_head_mix (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ)
    {t : ℕ} (htop : ¬ IsTop d t) {x : Experiment Θ × ℕ} (hpt : p t ≠ 0)
    (hS : (St [x]).Nonempty) (hnr : ¬ Revealed [x]) (hm : 1 ≤ d.m x) (ht : t = d.m x)
    (hw0 : 0 ≤ d.wI x) (hw1 : d.wI x ≤ 1) (hwI : d.wI x * (d.vH x - imitVal E d [x]) = 0) :
    Gn E d (hd [x]) t [x] (naiveBelief E [x]) ≤
      contValueExp E (GD E d) (αD E p d) t [x] (naiveBelief E [x]) := by
  classical
  have hne : ([x] : Hist Θ) ≠ [] := by simp
  have hhd : hd [x] = x := rfl
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hl : ([x] : Hist Θ).length + (n + 1) = n + 1 + 1 := by simp; omega
  have hn : nextD E d (n + 1) [x] = mixRU (d.wI x) := by
    rw [nextD_nt d E htop (by simp) hnr]
    unfold need
    rw [nU_single, hhd, if_neg (by omega), if_neg (by simp; omega), if_pos (by simp; omega),
      if_pos ⟨rfl, ht⟩]
  have hbd := bdd_recvValue E (αD E p d)
  have hθ : ∀ θ ∈ St [x], d.wI x * max (d.vL x) (E.uState θ) + (1 - d.wI x) * d.vH x ≤
      expect ((GD E d).contExp θ (n + 1) [x]) (recvValue E (αD E p d)) := by
    intro θ hθ
    rw [expect_mix d E hl hw0 hw1 hn θ hbd]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hw0) (mul_le_mul_of_nonneg_left ?_ (by linarith))
    · refine le_expect_of_support _ (bdd_expect _ hbd) fun s hs => ?_
      obtain rfl := revE_ne hs
      have hne' : ([x] ++ [((revE : Experiment Θ), code θ)] : Hist Θ) ≠ [] := by simp
      have hS' := St_snoc_rev hθ
      have hg := tg_rev d E Hd hvrev htop n ([x] ++ [((revE : Experiment Θ), code θ)]) hne'
        (by simp; omega) hS'
      have hc : cval d E θ n ([x] ++ [((revE : Experiment Θ), code θ)]) =
          max (d.vL x) (E.uState θ) := by
        unfold cval
        rw [hd_append hne, nU_snoc_rev E hne, nU_single, hhd, if_neg (by omega)]
      rw [hc] at hg
      refine expect_ge_of_TermGood d E p H I hne' hpt (by simp) (by rw [hS']; simp) ?_
      have : n + 1 + 1 - ([x] ++ [((revE : Experiment Θ), code θ)] : Hist Θ).length = n := by simp
      rw [this]; exact hg
    · refine le_expect_of_support _ (bdd_expect _ hbd) fun s hs => ?_
      obtain rfl := unifE_out hs
      rw [snoc_unif_eq]
      have hne' : ([x] ++ [unifP] : Hist Θ) ≠ [] := by simp
      have hg := tg_Bu d E htop n ([x] ++ [unifP]) hne' (by simp; omega)
        (by rwa [St_snoc_unif]) (by rwa [Revealed, St_snoc_unif]) (by rw [hd_append hne]; exact hm)
        (by rw [hd_append hne, nU_snoc_unif hne, nU_single, hhd]; omega)
        (by rw [imitVal_snoc_unif d E hne, hd_append hne]; exact H.hImit x hm)
        (fun _ h' => by have h1 := h'.1; simp at h1)
      rw [hd_append hne, hhd] at hg
      refine expect_ge_of_TermGood d E p H I hne' hpt (by simp) (by rwa [St_snoc_unif]) ?_
      have : n + 1 + 1 - ([x] ++ [unifP] : Hist Θ).length = n := by simp
      rw [this]; exact hg
  have hsum : d.vH x ≤ contValueExp E (GD E d) (αD E p d) (n + 1) [x] (naiveBelief E [x]) := by
    unfold contValueExp
    have hμ := naiveBelief_simplex' E hS
    calc d.vH x = ∑ θ, naiveBelief E [x] θ *
          (d.wI x * max (d.vL x) (E.uState θ) + (1 - d.wI x) * d.vH x) := by
          simp only [mul_add, Finset.sum_add_distrib]
          have e1 : ∑ θ, naiveBelief E [x] θ * (d.wI x * max (d.vL x) (E.uState θ)) =
              d.wI x * imitVal E d [x] := by
            unfold imitVal; rw [Finset.mul_sum, hhd]
            refine Finset.sum_congr rfl fun θ _ => by rw [max_comm]; ring
          rw [e1, ← Finset.sum_mul, hμ.2, one_mul]
          have : d.wI x * imitVal E d [x] = d.wI x * d.vH x := by linarith [hwI]
          rw [this]; ring
      _ ≤ _ := Finset.sum_le_sum fun θ _ => by
          by_cases h0 : naiveBelief E [x] θ = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hθ θ (mem_St_of_naiveBelief E h0)) (hμ.1 θ)
  refine le_trans ?_ hsum
  unfold Gn Gg
  rw [hhd, nU_single]
  simp only [List.length_singleton]
  rw [if_neg (by omega), if_pos ⟨hm, by omega⟩]
  refine max_le le_rfl ?_
  have := H.hImit x hm
  unfold imitVal at this
  exact this
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
def MixHyp : Prop :=
  ∀ x, 0 ≤ d.wI x ∧ d.wI x ≤ 1 ∧ d.wI x * (d.vH x - imitVal E d [x]) = 0
theorem exp_full (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E) {t : ℕ} {h : Hist Θ}
    (hne : h ≠ []) (hpt : p t ≠ 0) (hlen : h.length = t + 1) (b : Θ → ℝ)
    (hb0 : ∀ θ, 0 ≤ b θ) (hb : ∀ θ, b θ ≠ 0 → θ ∈ St h) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h b ≤ contValueExp E (GD E d) (αD E p d) t h b := by
  unfold contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases h0 : b θ = 0
  · rw [h0, zero_mul, zero_mul]
  rw [contExp_full σs' θ hlen, contExp_full (GD E d) θ hlen]
  exact mul_le_mul_of_nonneg_left
    (expect_disc_optD d E p H I Hd hne hpt hlen.le (hb θ h0) σs') (hb0 θ)
theorem exp_naive_n (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) (Hw : MixHyp d E)
    {t : ℕ} (htop : ¬ IsTop d t) {h : Hist Θ} (hne : h ≠ []) (hpt : p t ≠ 0)
    (hl : h.length ≤ t + 1) (hS : (St h).Nonempty) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  classical
  have hq := naiveBelief_simplex' E hS
  rcases Nat.lt_or_ge h.length (t + 1) with hlt | hge
  · have hnt : ∀ N, d.Ntop = some N → t < N := by
      intro N hN
      rcases Nat.lt_trichotomy t N with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hN) htop
      · exact absurd (H.hmax N hN t h1) hpt
    refine (dev_le_n d E p H I hne hpt hl hS hnt σs').trans ?_
    by_cases hmix : ¬ Revealed h → ¬ (h.length = 1 ∧ t = d.m (hd h))
    · exact eq_ge_n d E p H I Hd hvrev htop hne hpt (by omega) hS hmix
    · push_neg at hmix
      obtain ⟨hnr, h1, ht⟩ := hmix
      obtain ⟨x, rfl⟩ : ∃ x, h = [x] := by
        match h, h1 with
        | [x], _ => exact ⟨x, rfl⟩
      have hm : 1 ≤ d.m x := by simp at hlt; exact (show d.m (hd [x]) = d.m x from rfl) ▸ (by omega)
      obtain ⟨hw0, hw1, hw⟩ := Hw x
      exact eq_ge_head_mix d E p H I Hd hvrev htop hpt hS hnr hm ht hw0 hw1 hw
  · exact exp_full d E p H I Hd hne hpt (by omega) _ hq.1
      (fun θ h0 => mem_St_of_naiveBelief E h0) σs'
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A)
open Classical in
theorem disc_val_revealed' (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} {hs : Hist Θ}
    (htc : IsTop d t → chainOut (ejAt E d) hs = none) (hne : hs ≠ []) {θ : Θ} (hS : St hs = {θ}) {D : Finset ℕ}
    (hD : discD E d t hs D ≠ 0) :
    RtD E d (disclosed hs D) = if Certified d hs ∧ 1 ≤ d.m (hd hs)
      then max (d.vH (hd hs)) (E.uState θ) else max (d.vL (hd hs)) (E.uState θ) := by
  classical
  have hθ : θ ∈ St hs := by rw [hS]; simp
  by_cases h1 : hs.length ≤ 1
  · obtain ⟨x, rfl⟩ : ∃ x, hs = [x] := by
      cases hs with
      | nil => exact absurd rfl hne
      | cons x r => exact ⟨x, by have : r = [] := by simpa using h1
                                 rw [this]⟩
    rw [disclosed_single', RtD_single, if_neg (fun h => Hd.hmRev x h.2 ⟨θ, hS⟩), hd_cons,
      hvrev x θ hS, max_self]
  by_cases h2 : ∃ x s, hs = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t
  · obtain ⟨x, s, rfl, htop⟩ := h2
    have hs : s = code θ := revE_ne (mem_St.1 hθ ((revE : Experiment Θ), s) (by simp))
    subst hs
    rw [discD_rev d E htop, decode_code] at hD
    have hnc : ¬ (Certified d [x, ((revE : Experiment Θ), code θ)] ∧
        1 ≤ d.m (hd [x, ((revE : Experiment Θ), code θ)])) := by
      rintro ⟨hc, hm⟩
      unfold Certified at hc
      rw [nU_rev E] at hc; omega
    rw [if_neg hnc, hd_cons, disclosed_pair]
    rcases mixD_support hD with rfl | rfl
    · have hc : d.cL x θ ≠ 0 := by
        intro h0; rw [h0, mixD_empty le_rfl zero_le_one] at hD; simp at hD
      have hle : E.uState θ ≤ d.vL x := by
        by_contra hlt; exact hc (Hd.hfp0 x θ (not_le.1 hlt))
      simp only [Finset.notMem_empty, if_false, RtD_single]
      exact (max_eq_left hle).symm
    · have hc : d.cL x θ ≠ 1 := by
        intro h0; rw [h0, mixD_one zero_le_one le_rfl] at hD; simp at hD
      have hle : d.vL x ≤ E.uState θ := by
        by_contra hlt; exact hc (Hd.hfp1 x θ (not_le.1 hlt))
      simp only [Finset.mem_singleton, if_true]
      rw [RtD_revpair d E x hθ, max_eq_right hle]
  unfold discD at hD
  rw [if_neg h1, dif_neg h2, if_neg (fun h => h.2.2 (htc h.1)), if_pos ⟨θ, hS⟩] at hD
  obtain rfl := pure_ne hD
  have hthG : thG E hs = θ := thG_of_single E hS
  have hnHM : ¬ IsHM d hs := not_IsHM_of_revealed d Hd.hmRev ⟨θ, hS⟩
  have hRt : RtD E d hs = E.uState θ := RtD_revealed d E h1 hnHM hS
  unfold revD
  rw [hthG]
  split_ifs with hc hv hv'
  · rw [disclosed_allD, hRt, max_eq_right hv.le]
  · rw [RtD_cert d E hne hc.1 hc.2, max_eq_left (not_lt.1 hv)]
  · rw [disclosed_allD, hRt]
    rcases hv' with h | h
    · exact (max_eq_right h.le).symm
    · rw [h.1, max_self]
  · have hdis0 : disclosed hs ∅ = [hd hs] := by
      cases hs with
      | nil => exact absurd rfl hne
      | cons y r => rw [disclosed_empty]; rfl
    rw [hdis0, RtD_single]
    push Not at hv'
    exact (max_eq_left hv'.1).symm
theorem tg_rev' (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + n = t + 1 → St h = {θ} →
      (IsTop d t → chainOut (ejAt E d) h = none) →
      TermGood d E (cval d E θ n h) θ t n h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hS htc
    refine TermGood_stop d E (Or.inr rfl) fun D hD => ?_
    rw [disc_val_revealed' d E Hd hvrev htc hne hS hD]
    unfold cval Certified
    simp only [add_zero]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h2.2, h2.1⟩ h1
    · exact le_rfl
  | succ n ih =>
    intro h hne hl hS htc
    have hthG : thG E h = θ := thG_of_single E hS
    have hnx : nextD E d t h = if 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧
        E.uState θ < d.vH (hd h) then PMF.pure (some unifE) else PMF.pure none := by
      unfold nextD
      rw [if_neg (by omega), if_neg (fun h' => h'.2 (htc h'.1)), if_pos ⟨θ, hS⟩, hthG]
    by_cases hc : 1 ≤ need d h ∧ need d h ≤ t + 1 - h.length ∧ E.uState θ < d.vH (hd h)
    · rw [if_pos hc] at hnx
      refine TermGood_step d E hnx fun s hs => ?_
      obtain rfl := unifE_out hs
      rw [snoc_unif_eq]
      have hS' : St (h ++ [unifP]) = {θ} := by rw [St_snoc_unif, hS]
      have := ih (h ++ [unifP]) (by simp) (by simp; omega) hS'
        (fun ht => by rw [← snoc_unif_eq, chainOut_snoc_unif]; exact htc ht)
      have hcv : cval d E θ n (h ++ [unifP]) = cval d E θ (n + 1) h := by
        unfold cval
        rw [hd_append hne, nU_snoc_unif hne]
        congr 1
        apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rwa [hcv] at this
    · rw [if_neg hc] at hnx
      refine TermGood_stop d E (Or.inl hnx) fun D hD => ?_
      rw [disc_val_revealed' d E Hd hvrev htc hne hS hD]
      unfold cval Certified
      unfold need at hc
      split_ifs with hcd hcert hcert
      · exact le_rfl
      · have hge : d.vH (hd h) ≤ E.uState θ := by
          by_contra hlt; push Not at hlt
          exact hc ⟨by omega, by omega, hlt⟩
        have hLH := Hd.hVH _ hcd.1
        rw [max_eq_right (hLH.trans hge), max_eq_right hge]
      · exact absurd ⟨hcert.2, by omega⟩ hcd
      · exact le_rfl
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A)
theorem chain_val (Hd : DiscHyp d E) {t : ℕ} {hs : Hist Θ} (htop : IsTop d t)
    (hl : hs.length = t + 1) {s : ℕ} (hc : chainOut (ejAt E d) hs = some s) {θ : Θ}
    (hθ : θ ∈ St hs) (hlenTop : ∀ N, d.Ntop = some N → hs.length ≤ N + 1) :
    Gt E d (hd hs) t hs (naiveBelief E hs) ≤ RtD E d (disclosed hs (chainD E d hs)) := by
  classical
  have hopt' := chain_optD d E Hd htop hl hc hθ hlenTop
  obtain ⟨h', k, hne', hhs0⟩ := chainOut_spec hc
  have hθ1 : θ ∈ St (h' ++ [(ejAt E d h', s)]) :=
    mem_St.2 fun z hz => mem_St.1 hθ z (by rw [hhs0]; exact List.mem_append_left _ hz)
  have hθh : θ ∈ St h' := mem_St.2 fun z hz => mem_St.1 hθ1 z (List.mem_append_left _ hz)
  obtain ⟨o, rfl⟩ : ∃ o : Option A, s = ocode Θ o :=
    ejAt_support E d.Jf (mem_St.1 hθ1 (ejAt E d h', s) (by simp))
  obtain ⟨hJ, hopt⟩ := Hd.hJopt h' ⟨θ, hθh⟩
  obtain ⟨hm, hpost⟩ := chain_post d E hJ hθ1
  have hunif : (unifE, 0) = (unifP : Experiment Θ × ℕ) := rfl
  have hq : naiveBelief E hs = fun θ => d.Jf h' θ o / LP.mass (d.Jf h') o := by
    rw [hhs0, hunif, naiveBelief_unifs, hpost]
  have hS : (St hs).Nonempty := ⟨θ, hθ⟩
  have hqs := naiveBelief_simplex' E hS
  have hhd : hd hs = hd h' := by
    rw [hhs0, List.append_assoc]; exact hd_append hne' _
  have hlenk : k = t - h'.length := by
    have := congrArg List.length hhs0
    simp only [List.length_append, List.length_singleton, List.length_replicate] at this
    omega
  have hnUhs : nU hs = nU h' + k := by
    rw [hhs0, hunif, nU_unifs (by simp), nU_snoc hne', if_neg]
    · simp
    · intro he; exact ejE_ne_unifE E _ _ (congrArg Prod.fst he)
  have hnil : hs ≠ [] := by rw [hhs0]; simp
  have hvJ : vJ d h' = if Certified d hs ∧ 1 ≤ d.m (hd hs) then d.vH (hd hs) else d.vL (hd hs) := by
    unfold vJ Certified
    rw [hhd, hnUhs, hlenk]
    by_cases hc1 : 1 ≤ d.m (hd h') ∧ d.m (hd h') ≤ nU h' + (t - h'.length)
    · rw [if_pos ⟨hc1.1, t, htop, hc1.2⟩, if_pos ⟨hc1.2, hc1.1⟩]
    · rw [if_neg, if_neg (fun h => hc1 ⟨h.2, h.1⟩)]
      rintro ⟨h1, N, hN, h2⟩
      rw [htop] at hN; obtain rfl := Option.some.inj hN
      exact hc1 ⟨h1, h2⟩
  have hLP : LP.lpVal E (vJ d h') (naiveBelief E hs) ≤ LP.val E (vJ d h') o := by
    rw [hq]; exact LP.lpVal_post_le E _ hJ hopt hm
  have hval : LP.val E (vJ d h') o ≤ RtD E d (disclosed hs (chainD E d hs)) := by
    cases o with
    | none =>
      show vJ d h' ≤ _
      rw [hvJ]
      split_ifs with hcm
      · rw [← RtD_cert d E hnil hcm.1 hcm.2]; exact hopt' _
      · have hdis0 : disclosed hs ∅ = [hd hs] := by
          obtain ⟨y, r, hy⟩ : ∃ y r, hs = y :: r := by
            cases hh : hs with
            | nil => exact absurd hh hnil
            | cons y r => exact ⟨y, r, rfl⟩
          rw [hy, disclosed_empty, hd_cons]
        refine le_trans (le_of_eq ?_) (hopt' ∅)
        rw [hdis0]; unfold RtD; rw [if_pos (by simp), hd_cons]
    | some a =>
      show E.us a ≤ _
      have hus : E.us a ≤ E.uBar (naiveBelief E hs) := by
        rw [hq]; exact Infra.us_le_uBar E (astar_of_obedient E hJ.2.2 hm)
      refine hus.trans (le_trans (le_of_eq ?_) (hopt' (allD hs)))
      rw [disclosed_allD]
      have hl1 : ¬ hs.length ≤ 1 := by
        have := List.length_pos_of_ne_nil hne'
        have h2 := congrArg List.length hhs0
        simp at h2; omega
      have hnHM : ¬ IsHM d hs := by
        rintro ⟨-, h2⟩
        have hmem : (ejAt E d h', ocode Θ (some a)) ∈ hs.tail := by
          obtain ⟨y, r, hy⟩ : ∃ y r, h' = y :: r := by
            cases h' with
            | nil => exact absurd rfl hne'
            | cons y r => exact ⟨y, r, rfl⟩
          rw [hhs0, hy]; simp
        rw [h2] at hmem
        exact ejE_ne_unifE E _ _ (congrArg Prod.fst (List.eq_of_mem_replicate hmem))
      by_cases hrv : Revealed hs
      · obtain ⟨θ', hθ'⟩ := hrv
        rw [RtD_revealed d E hl1 hnHM hθ', naiveBelief_single_of E hθ']; rfl
      · unfold RtD
        unfold IsHM at hnHM
        rw [if_neg hl1, if_neg hnHM, if_neg hrv, if_pos (by rw [hl]; exact htop)]
  have hmain : LP.lpVal E (vJ d h') (naiveBelief E hs) ≤ RtD E d (disclosed hs (chainD E d hs)) :=
    hLP.trans hval
  unfold Gt Gg
  rw [hl, Nat.sub_self, add_zero]
  have hCert : ∀ h1 : 1 ≤ d.m (hd hs), d.m (hd hs) ≤ nU hs →
      vJ d h' = d.vH (hd hs) := fun h1 h2 => by
    rw [hvJ, if_pos ⟨h2, h1⟩]
  split_ifs with hA hB
  · rwa [← hCert hA.1 (by omega)]
  · refine max_le ?_ ?_
    · rw [← RtD_cert d E hnil (show Certified d hs by unfold Certified; omega) hB.1]; exact hopt' _
    · refine le_trans (lpVal_mono_v E (Hd.hVH _ hB.1) hqs) ?_
      rwa [← hCert hB.1 (by omega)]
  · have : vJ d h' = d.vL (hd hs) := by
      rw [hvJ, if_neg]
      rintro ⟨h1, h2⟩
      unfold Certified at h1
      rcases Nat.lt_or_ge (d.m (hd hs)) (nU hs) with h3 | h3
      · exact hA ⟨h2, by omega⟩
      · exact hB ⟨h2, by omega⟩
    rwa [← this]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem Gg_snoc_unif {m : ℕ} {vH : ℝ} {FA FC : (Θ → ℝ) → ℝ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length ≤ t) (μ : Θ → ℝ) :
    Gg m vH FA FC t (h ++ [unifP]) μ = Gg m vH FA FC t h μ := by
  unfold Gg
  rw [nU_snoc_unif hne]
  simp only [List.length_append, List.length_singleton]
  have e : nU h + 1 + (t + 1 - (h.length + 1)) = nU h + (t + 1 - h.length) := by omega
  rw [e]
theorem Gt_snoc_unif {x : Experiment Θ × ℕ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length ≤ t) (μ : Θ → ℝ) : Gt E d x t (h ++ [unifP]) μ = Gt E d x t h μ :=
  Gg_snoc_unif hne hl μ
theorem chainOut_snoc_unifP (h : Hist Θ) :
    chainOut (ejAt E d) (h ++ [unifP]) = chainOut (ejAt E d) h :=
  chainOut_snoc_unif _ h
theorem tg_chain (Hd : DiscHyp d E) {t : ℕ} (htop : IsTop d t) {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + n = t + 1 → chainOut (ejAt E d) h ≠ none →
      θ ∈ St h → TermGood d E (Gt E d (hd h) t h (naiveBelief E h)) θ t n h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hc hθ
    refine TermGood_stop d E (Or.inr rfl) fun D hD => ?_
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hc
    have hl1 : ¬ h.length ≤ 1 := by
      intro h1
      obtain ⟨h', k, hne', rfl⟩ := chainOut_spec hs
      have := List.length_pos_of_ne_nil hne'
      simp at h1; omega
    have hnp : ¬ ∃ x s, h = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t :=
      fun ⟨_, _, _, h'⟩ => h' htop
    unfold discD at hD
    rw [if_neg hl1, dif_neg hnp, if_pos ⟨htop, by omega, hc⟩] at hD
    obtain rfl := pure_ne hD
    exact chain_val d E Hd htop (by omega) hs hθ (fun N hN => by
      rw [htop] at hN; obtain rfl := Option.some.inj hN; omega)
  | succ n ih =>
    intro h hne hl hc hθ
    have hn : nextD E d t h = PMF.pure (some unifE) := by
      unfold nextD; rw [if_neg (by omega), if_pos ⟨htop, hc⟩]
    refine TermGood_step d E hn fun s hs => ?_
    obtain rfl := unifE_out hs
    rw [snoc_unif_eq]
    have := ih (h ++ [unifP]) (by simp) (by simp; omega) (by rwa [chainOut_snoc_unifP])
      (by rwa [St_snoc_unif])
    rwa [hd_append hne, Gt_snoc_unif d E hne (by omega), naiveBelief_snoc_unif] at this
theorem eq_ge_chain (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E) {t : ℕ}
    (htop : IsTop d t) {h : Hist Θ} (hne : h ≠ []) (hpt : p t ≠ 0) (hl : h.length ≤ t + 1)
    (hS : (St h).Nonempty) (hc : chainOut (ejAt E d) h ≠ none) :
    Gt E d (hd h) t h (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  have := sum_le_eq d E p H I hne hpt hl hS (fun _ => Gt E d (hd h) t h (naiveBelief E h))
    fun θ hθ => tg_chain d E Hd htop _ h hne (by omega) hc hθ
  rwa [sum_naive_const E hS] at this
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem lpVal_ge_val (E : Environment Θ A) (v : ℝ) {b : Θ → ℝ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E b) {o : Option A} (hm : 0 < LP.mass J o) :
    LP.val E v o ≤ LP.lpVal E v (fun θ => J θ o / LP.mass J o) := by
  classical
  set J' : Θ → Option A → ℝ := fun θ o' => if o' = o then J θ o / LP.mass J o else 0
  have hJ' : J' ∈ LP.jointSet E (fun θ => J θ o / LP.mass J o) := by
    refine ⟨fun θ o' => ?_, fun θ => ?_, fun a a' => ?_⟩
    · simp only [J']; split_ifs
      · exact div_nonneg (hJ.1 θ o) hm.le
      · exact le_rfl
    · simp [J']
    · simp only [J']
      split_ifs with ha
      · subst ha
        have := hJ.2.2 a a'
        have e : ∑ θ, J θ (some a) / LP.mass J (some a) * (E.ur θ a - E.ur θ a') =
            (∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a')) / LP.mass J (some a) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun θ _ => by ring
        rw [e]; exact div_nonneg this hm.le
      · simp
  refine le_trans (le_of_eq ?_) (LP.le_lpVal E hJ')
  unfold LP.lpObj
  simp only [J', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  unfold LP.mass at hm ⊢
  rw [div_self hm.ne', one_mul]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem val_le_Gt_child (Hd : DiscHyp d E) {t : ℕ} (htop : IsTop d t) {h : Hist Θ} (hne : h ≠ [])
    (hl : h.length ≤ t) {o : Option A} {θ : Θ} (hθ : θ ∈ St (h ++ [(ejAt E d h, ocode Θ o)]))
    (hJ : d.Jf h ∈ LP.jointSet E (naiveBelief E h)) :
    LP.val E (vJ d h) o ≤ Gt E d (hd (h ++ [(ejAt E d h, ocode Θ o)])) t
      (h ++ [(ejAt E d h, ocode Θ o)]) (naiveBelief E (h ++ [(ejAt E d h, ocode Θ o)])) := by
  classical
  obtain ⟨hm, hpost⟩ := chain_post d E hJ hθ
  have hnU : nU (h ++ [(ejAt E d h, ocode Θ o)]) = nU h := by
    rw [nU_snoc hne, if_neg]
    · simp
    · intro he; exact ejE_ne_unifE E _ _ (congrArg Prod.fst he)
  have hge := lpVal_ge_val E (vJ d h) hJ hm
  have hgeL := lpVal_ge_val E (d.vL (hd h)) hJ hm
  have hgeH := lpVal_ge_val E (d.vH (hd h)) hJ hm
  unfold Gt Gg
  rw [hd_append hne, hnU, hpost]
  simp only [List.length_append, List.length_singleton]
  have e : t + 1 - (h.length + 1) = t - h.length := by omega
  rw [e]
  have hvJ : vJ d h = if 1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + (t - h.length) then d.vH (hd h)
      else d.vL (hd h) := by
    unfold vJ
    by_cases hc : 1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + (t - h.length)
    · rw [if_pos ⟨hc.1, t, htop, hc.2⟩, if_pos hc]
    · rw [if_neg hc, if_neg]
      rintro ⟨h1, N, hN, h2⟩
      rw [htop] at hN; obtain rfl := Option.some.inj hN
      exact hc ⟨h1, h2⟩
  split_ifs with hA hB
  · rwa [hvJ, if_pos ⟨hA.1, by omega⟩]
  · rw [hvJ, if_pos ⟨hB.1, by omega⟩]
    cases o with
    | none => exact le_max_left _ _
    | some a => exact le_trans (by rfl) (hgeL.trans (le_max_right _ _))
  · have : vJ d h = d.vL (hd h) := by
      rw [hvJ, if_neg]
      rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (d.m (hd h)) (nU h + (t - h.length)) with h3 | h3
      · exact hA ⟨h1, by omega⟩
      · exact hB ⟨h1, by omega⟩
    rw [this] at hge
    convert hge using 2
theorem eq_ge_ej (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E) {t : ℕ}
    (htop : IsTop d t) {h : Hist Θ} (hne : h ≠ []) (hpt : p t ≠ 0) (hl : h.length ≤ t)
    (hS : (St h).Nonempty) (hn : nextD E d t h = PMF.pure (some (ejAt E d h))) :
    LP.lpVal E (vJ d h) (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  classical
  obtain ⟨hJ, hopt⟩ := Hd.hJopt h hS
  set J := d.Jf h
  set b := naiveBelief E h
  have hb := naiveBelief_simplex' E hS
  have hbd := bdd_recvValue E (αD E p d)
  obtain ⟨n, hn1⟩ : ∃ n, h.length + (n + 1) = t + 1 := ⟨t - h.length, by omega⟩
  have hstep := fun θ => contExp_step_bind (GD E d) θ hn1 (q := PMF.pure (ejAt E d h))
    (by rw [PMF.pure_map]; exact hn)
  have hθ : ∀ θ, 0 < b θ → ∑ o, J θ o / b θ * LP.val E (vJ d h) o ≤
      expect ((GD E d).contExp θ t h) (recvValue E (αD E p d)) := by
    intro θ hbθ
    rw [hstep θ, PMF.pure_bind, expect_bind _ _ hbd]
    have hw : (∀ o, 0 ≤ J θ o / b θ) ∧ ∑ o, J θ o / b θ = 1 :=
      ⟨fun o => div_nonneg (hJ.1 θ o) hbθ.le, by rw [← Finset.sum_div, hJ.2.1 θ, div_self hbθ.ne']⟩
    show _ ≤ expect ((vecPMF fun o => J θ o / b θ).map (ocode Θ)) _
    rw [expect_map _ _ (bdd_expect _ hbd), expect_fintype]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [vecPMF_apply hw, ENNReal.toReal_ofReal (hw.1 o)]
    by_cases h0 : J θ o = 0
    · rw [h0, zero_div, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 o)
    have hθc : θ ∈ St (h ++ [(ejAt E d h, ocode Θ o)]) := by
      have hθh : θ ∈ St h := by
        refine mem_St_of_naiveBelief E hbθ.ne'
      refine mem_St.2 fun z hz => ?_
      rcases List.mem_append.1 hz with hz | hz
      · exact mem_St.1 hθh z hz
      · rw [List.mem_singleton.1 hz]
        show ejE J b θ (ocode Θ o) ≠ 0
        rw [ejE_apply_ocode hbθ (hJ.1 θ) (hJ.2.1 θ)]
        exact ENNReal.ofReal_pos.2 (div_pos (lt_of_le_of_ne (hJ.1 θ o) (Ne.symm h0)) hbθ) |>.ne'
    have hc : chainOut (ejAt E d) (h ++ [(ejAt E d h, ocode Θ o)]) = some (ocode Θ o) :=
      chainOut_snoc_ej (ejAt E d) h hne _ (fun he => ejE_ne_unifE E _ _ (congrArg Prod.fst he))
    have hg := tg_chain d E Hd htop n (h ++ [(ejAt E d h, ocode Θ o)]) (by simp)
      (by simp; omega) (by rw [hc]; simp) hθc
    have hlen : t + 1 - (h ++ [(ejAt E d h, ocode Θ o)]).length = n := by simp; omega
    refine (val_le_Gt_child d E Hd htop hne hl hθc hJ).trans ?_
    refine expect_ge_of_TermGood d E p H I (by simp) hpt (by simp; omega) hθc ?_
    rw [hlen]; exact hg
  have hJ0 : ∀ θ o, b θ = 0 → J θ o = 0 := fun θ o h0 =>
    le_antisymm (h0 ▸ LP.jointSet_bound E hJ θ o) (hJ.1 θ o)
  rw [← hopt]
  unfold LP.lpObj contValueExp
  refine Finset.sum_le_sum fun θ _ => ?_
  rcases (hb.1 θ).lt_or_eq with hpos | hzero
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hθ θ hpos) hpos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  · have hz : b θ = 0 := hzero.symm
    rw [hz, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun o _ => by rw [hJ0 θ o hzero.symm, zero_mul])
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
open Classical in
theorem nextD_top {t : ℕ} {h : Hist Θ} (htop : IsTop d t) (hl : h.length < t + 1)
    (hc : chainOut (ejAt E d) h = none) (hnr : ¬ Revealed h) :
    nextD E d t h =
      (if need d h = 0 then PMF.pure (some (ejAt E d h))
       else if need d h + 1 ≤ t + 1 - h.length then PMF.pure (some unifE)
       else if need d h = t + 1 - h.length ∧
          LP.lpVal E (d.vL (hd h)) (naiveBelief E h) ≤ d.vH (hd h) then PMF.pure (some unifE)
       else PMF.pure (some (ejAt E d h))) := by
  unfold nextD
  rw [if_neg (by omega), if_neg (fun h' => h'.2 hc), if_neg hnr, if_pos htop]
theorem unif_value {t : ℕ} {h : Hist Θ} (hl : h.length ≤ t)
    (hn : nextD E d t h = PMF.pure (some unifE)) (b : Θ → ℝ) :
    contValueExp E (GD E d) (αD E p d) t h b =
      contValueExp E (GD E d) (αD E p d) t (h ++ [unifP]) b := by
  unfold contValueExp
  refine Finset.sum_congr rfl fun θ _ => ?_
  obtain ⟨n, hn1⟩ : ∃ n, h.length + (n + 1) = t + 1 := ⟨t - h.length, by omega⟩
  rw [contExp_step_bind (GD E d) θ hn1 (q := PMF.pure unifE) (by rw [PMF.pure_map]; exact hn),
    PMF.pure_bind]
  show _ * expect ((PMF.pure 0).bind _) _ = _
  rw [PMF.pure_bind]; rfl
theorem tg_Bu_top {t : ℕ} (htop : IsTop d t) {θ : Θ} :
    ∀ n (h : Hist Θ), h ≠ [] → h.length + n = t + 1 → θ ∈ St h → ¬ Revealed h →
      chainOut (ejAt E d) h = none → 1 ≤ d.m (hd h) → d.m (hd h) = nU h + n →
      LP.lpVal E (d.vL (hd h)) (naiveBelief E h) ≤ d.vH (hd h) →
      TermGood d E (d.vH (hd h)) θ t n h := by
  classical
  intro n
  induction n with
  | zero =>
    intro h hne hl hθ hnr hc hm hB hI
    refine TermGood_stop d E (Or.inr rfl) fun D hD => ?_
    have hcert : Certified d h := by unfold Certified; omega
    have hl2 : ¬ h.length ≤ 1 := by
      intro h1
      obtain ⟨x, rfl⟩ : ∃ x, h = [x] := by
        cases h with
        | nil => exact absurd rfl hne
        | cons x r => exact ⟨x, by have : r = [] := by simpa using h1
                                   rw [this]⟩
      rw [nU_single] at hB; omega
    have hnp : ¬ ∃ x s, h = [x, ((revE : Experiment Θ), s)] ∧ ¬ IsTop d t :=
      fun ⟨_, _, _, h'⟩ => h' htop
    unfold discD at hD
    rw [if_neg hl2, dif_neg hnp, if_neg (fun h' => h'.2.2 hc), if_neg hnr] at hD
    obtain rfl := pure_ne hD
    rw [← RtD_cert d E hne hcert hm]
    exact argD_max d E h _
  | succ n ih =>
    intro h hne hl hθ hnr hc hm hB hI
    have hn : nextD E d t h = PMF.pure (some unifE) := by
      rw [nextD_top d E htop (by omega) hc hnr]
      unfold need
      rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hI⟩]
    refine TermGood_step d E hn fun s hs => ?_
    obtain rfl := unifE_out hs
    rw [snoc_unif_eq]
    have := ih (h ++ [unifP]) (by simp) (by simp; omega) (by rwa [St_snoc_unif])
      (by rwa [Revealed, St_snoc_unif]) (by rwa [chainOut_snoc_unifP])
      (by rwa [hd_append hne]) (by rw [hd_append hne, nU_snoc_unif hne]; omega)
      (by rw [hd_append hne, naiveBelief_snoc_unif]; exact hI)
    rwa [hd_append hne] at this
theorem vJ_top {t : ℕ} (htop : IsTop d t) (h : Hist Θ) :
    vJ d h = if 1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + (t - h.length) then d.vH (hd h)
      else d.vL (hd h) := by
  classical
  unfold vJ
  by_cases hc : 1 ≤ d.m (hd h) ∧ d.m (hd h) ≤ nU h + (t - h.length)
  · rw [if_pos ⟨hc.1, t, htop, hc.2⟩, if_pos hc]
  · rw [if_neg hc, if_neg]
    rintro ⟨h1, N, hN, h2⟩
    rw [htop] at hN; obtain rfl := Option.some.inj hN
    exact hc ⟨h1, h2⟩
theorem eq_ge_t_core (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} (htop : IsTop d t)
    (hpt : p t ≠ 0) {k : ℕ} {h : Hist Θ} (hne : h ≠ []) (hl : h.length + (k + 1) = t + 1)
    (hS : (St h).Nonempty) (hc : chainOut (ejAt E d) h = none)
    (ih : 1 ≤ k → Gt E d (hd h) t (h ++ [unifP]) (naiveBelief E h) ≤
        contValueExp E (GD E d) (αD E p d) t (h ++ [unifP]) (naiveBelief E h)) :
    Gt E d (hd h) t h (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  classical
  have hq := naiveBelief_simplex' E hS
  have hvv := Hd.hVH (hd h)
  have hej : ∀ hn : nextD E d t h = PMF.pure (some (ejAt E d h)),
      LP.lpVal E (vJ d h) (naiveBelief E h) ≤
        contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) :=
    fun hn => eq_ge_ej d E p H I Hd htop hne hpt (by omega) hS hn
  have hk : t + 1 - h.length = k + 1 := by omega
  have htk : t - h.length = k := by omega
  by_cases hr : Revealed h
  · obtain ⟨θ0, h0⟩ := hr
    have hsum := sum_le_eq d E p H I hne hpt (by omega) hS
      (fun θ => cval d E θ (t + 1 - h.length) h) fun θ hθ => by
        rw [h0, Finset.mem_singleton] at hθ; subst hθ
        exact tg_rev' d E Hd hvrev _ h hne (by omega) h0 (fun _ => hc)
    refine le_trans ?_ hsum
    rw [naiveBelief_single_of E h0]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have hs1 := LP.lpVal_single_le E (d.vH (hd h)) θ0
    have hs2 := LP.lpVal_single_le E (d.vL (hd h)) θ0
    unfold Gt Gg cval
    split_ifs with h1 h2 h3 h4 h5
    · exact hs1.trans (le_of_eq (max_comm _ _))
    · omega
    · exact max_le (le_max_left _ _) (hs2.trans (max_le (le_max_right _ _)
        ((hvv h3.1).trans (le_max_left _ _))))
    · omega
    · omega
    · exact hs2.trans (le_of_eq (max_comm _ _))
  have hnx := nextD_top d E htop (by omega) hc hr
  rw [hk] at hnx
  have hvJ := vJ_top d htop h
  rw [htk] at hvJ
  unfold need at hnx
  unfold Gt Gg
  rw [hk]
  by_cases h0 : d.m (hd h) - nU h = 0
  · rw [if_pos h0] at hnx
    refine le_trans (le_of_eq ?_) (hej hnx)
    by_cases hm : 1 ≤ d.m (hd h)
    · rw [if_pos ⟨hm, by omega⟩, hvJ, if_pos ⟨hm, by omega⟩]
    · rw [if_neg (fun h' => hm h'.1), if_neg (fun h' => hm h'.1), hvJ, if_neg (fun h' => hm h'.1)]
  rw [if_neg h0] at hnx
  by_cases hu : d.m (hd h) - nU h + 1 ≤ k + 1
  · rw [if_pos hu] at hnx
    rw [if_pos ⟨by omega, by omega⟩]
    have h1 := ih (by omega)
    rw [Gt_snoc_unif d E hne (by omega)] at h1
    rw [unif_value d E p (by omega) hnx]
    unfold Gt Gg at h1
    rwa [hk, if_pos ⟨by omega, by omega⟩] at h1
  rw [if_neg hu] at hnx
  by_cases hB : d.m (hd h) - nU h = k + 1 ∧ LP.lpVal E (d.vL (hd h)) (naiveBelief E h) ≤ d.vH (hd h)
  · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have hsum := sum_le_eq d E p H I hne hpt (by omega) hS (fun _ => d.vH (hd h))
      fun θ hθ => by
        rw [hk]
        exact tg_Bu_top d E htop (k + 1) h hne hl hθ hr hc (by omega) (by omega) hB.2
    rw [sum_naive_const E hS] at hsum
    exact le_trans (max_le le_rfl hB.2) hsum
  rw [if_neg hB] at hnx
  have hvL : vJ d h = d.vL (hd h) := by rw [hvJ, if_neg (by omega)]
  refine le_trans ?_ (hej hnx)
  rw [hvL, if_neg (by omega)]
  split_ifs with hB'
  · refine max_le ?_ le_rfl
    by_contra hlt; push_neg at hlt
    exact hB ⟨by omega, hlt.le⟩
  · exact le_rfl
theorem eq_ge_t_nc (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) {t : ℕ} (htop : IsTop d t)
    (hpt : p t ≠ 0) :
    ∀ k (h : Hist Θ), h ≠ [] → h.length + (k + 1) = t + 1 → (St h).Nonempty →
      chainOut (ejAt E d) h = none →
      Gt E d (hd h) t h (naiveBelief E h) ≤
        contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  intro k
  induction k with
  | zero =>
    intro h hne hl hS hc
    exact eq_ge_t_core d E p H I Hd hvrev htop hpt hne hl hS hc (fun h => absurd h (by omega))
  | succ k ih =>
    intro h hne hl hS hc
    refine eq_ge_t_core d E p H I Hd hvrev htop hpt hne hl hS hc fun _ => ?_
    have := ih (h ++ [unifP]) (by simp) (by simp; omega) (by rwa [St_snoc_unif])
      (by rwa [chainOut_snoc_unifP])
    rwa [hd_append hne, naiveBelief_snoc_unif] at this
end Dsn
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
def initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) : Set (Play Θ) :=
  {P | Feasible p P ∧ [x] <+: P.hs}
theorem node_sub_initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) (θ : Θ) (t : ℕ) :
    nodeSet p θ t [x] ⊆ initClass p x := fun P hP => ⟨hP.1, hP.2.2.2⟩
theorem initClass_sub (p : PMF ℕ) (x : Experiment Θ × ℕ) : initClass p x ⊆ feasibleSet p :=
  fun P hP => hP.1
theorem initClass_cover (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    initClass p x ⊆ ⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x] := by
  intro P hP
  exact Set.mem_iUnion.2 ⟨(P.t, P.θ), hP.1, rfl, rfl, hP.2⟩
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem node_sub_root (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeSet p θ t h ⊆ nodeSet p θ t [] :=
  fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩
theorem init_cross {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hΨne : (initClass p (σ₀, s₀)).Nonempty)
    (θ θ' : Θ) (t t' : ℕ) :
    ν (initClass p (σ₀, s₀)) (nodeSet p θ t [(σ₀, s₀)]) *
        (σ₀ θ' s₀ * ν (feasibleSet p) (nodeSet p θ' t' [])) =
      ν (initClass p (σ₀, s₀)) (nodeSet p θ' t' [(σ₀, s₀)]) *
        (σ₀ θ s₀ * ν (feasibleSet p) (nodeSet p θ t [])) := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  set X := nodeSet p θ t ([] : Hist Θ)
  set Y := nodeSet p θ' t' ([] : Hist Θ)
  set X' := nodeSet p θ t [x]
  set Y' := nodeSet p θ' t' [x]
  have hXX : X' ⊆ X := node_sub_root p θ t [x]
  have hYY : Y' ⊆ Y := node_sub_root p θ' t' [x]
  have hU : X' ∪ Y' ⊆ Ψ :=
    Set.union_subset (node_sub_initClass p x θ t) (node_sub_initClass p x θ' t')
  rcases Set.eq_empty_or_nonempty (X' ∪ Y') with hUe | hUne
  · have h1 : X' = ∅ := Set.subset_eq_empty Set.subset_union_left hUe
    have h2 : Y' = ∅ := Set.subset_eq_empty Set.subset_union_right hUe
    rw [h1, h2, hν.empty Ψ hΨF hΨne, zero_mul, zero_mul]
  · have hV : (X ∪ Y).Nonempty := hUne.mono (Set.union_subset_union hXX hYY)
    have hVF : X ∪ Y ⊆ feasibleSet p := Set.union_subset (fun P hP => hP.1) (fun P hP => hP.1)
    have c1 := hν.chain X' (X' ∪ Y') Ψ Set.subset_union_left hU hΨF hUne
    have c2 := hν.chain Y' (X' ∪ Y') Ψ Set.subset_union_right hU hΨF hUne
    have c3 := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hVF le_rfl hV
    have c4 := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hVF le_rfl hV
    have hodds := hind.odds_init θ θ' t t' σ₀ s₀
    unfold OddsCond at hodds
    rw [← c1, ← c2, ← c3, ← c4]
    calc ν (X' ∪ Y') X' * ν Ψ (X' ∪ Y') * (σ₀ θ' s₀ * (ν (X ∪ Y) Y * ν (feasibleSet p) (X ∪ Y)))
        = (ν (X' ∪ Y') X' * σ₀ θ' s₀ * ν (X ∪ Y) Y) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          ring
      _ = (ν (X' ∪ Y') Y' * σ₀ θ s₀ * ν (X ∪ Y) X) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          rw [hodds]
      _ = _ := by ring
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
attribute [local instance] measPlay
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem exists_init_node_pos {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (x : Experiment Θ × ℕ) (hΨne : (initClass p x).Nonempty) :
    ∃ i : ℕ × Θ, ν (initClass p x) (nodeSet p i.2 i.1 [x]) ≠ 0 := by
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  by_contra hall
  push_neg at hall
  have h1 : ν Ψ Ψ = 1 := hν.supported Ψ hΨF hΨne
  have h2 : cpsM hν Ψ hΨF hΨne (⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x]) = 0 := by
    rw [measure_iUnion_null_iff]
    intro i; rw [cpsM_apply]; exact hall i
  have h3 := measure_mono_null (initClass_cover p x) h2
  rw [cpsM_apply, h1] at h3
  exact one_ne_zero h3
theorem naiveLik_single (E : Environment Θ A) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E [x] θ = E.π0 θ * (x.1 θ x.2).toReal := by
  simp [naiveLik]
theorem senderBelief_init_naive {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (t : ℕ) (hSI : (senderInfo p t [(σ₀, s₀)]).Nonempty)
    (θ : Θ) : senderBelief ν p t [(σ₀, s₀)] θ = naiveBelief E [(σ₀, s₀)] θ := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  set SI := senderInfo p t [x]
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  have hSIΨ : SI ⊆ Ψ := fun P hP => ⟨hP.1, hP.2.2⟩
  have hSIF : SI ⊆ feasibleSet p := hSIΨ.trans hΨF
  have hΨne : Ψ.Nonempty := hSI.mono hSIΨ
  have hNSI : ∀ θ, nodeSet p θ t [x] ⊆ SI := fun θ P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩
  have hfin : ∀ B C, B ⊆ feasibleSet p → B.Nonempty → ν B C ≠ ⊤ := fun B C hB hBn =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hBn C)
  obtain ⟨P0, hP0⟩ := hSI
  have hpt : p t ≠ 0 := by have := hP0.1.1; rw [hP0.2.1] at this; exact this
  obtain ⟨⟨t1, θ1⟩, hpos1⟩ := exists_init_node_pos hν x hΨne
  have hN1ne : (nodeSet p θ1 t1 [x]).Nonempty := by
    rcases Set.eq_empty_or_nonempty (nodeSet p θ1 t1 [x]) with hc | hc
    · rw [hc] at hpos1; exact absurd (hν.empty Ψ hΨF hΨne) hpos1
    · exact hc
  obtain ⟨Q, hQ⟩ := hN1ne
  have hpt1 : p t1 ≠ 0 := by have := hQ.1.1; rw [hQ.2.2.1] at this; exact this
  have hq1 : σ₀ θ1 s₀ ≠ 0 := by
    have hmem : x ∈ Q.hs := by
      obtain ⟨r, hr⟩ := hQ.2.2.2; rw [← hr]; simp
    have := hQ.1.2.2.2.1 x hmem; rw [hQ.2.1] at this; exact this
  set n : Θ → ℝ := fun θ => (ν Ψ (nodeSet p θ t [x])).toReal with hn
  set L : Θ → ℝ := fun θ => naiveLik E [x] θ with hL
  have hLθ : ∀ θ, L θ = E.π0 θ * (σ₀ θ s₀).toReal := fun θ => naiveLik_single E x θ
  have hπ : ∀ θ, 0 < E.π0 θ := fun θ =>
    ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)
  have hL1 : 0 < L θ1 := by
    rw [hLθ]; exact mul_pos (hπ θ1) (ENNReal.toReal_pos hq1 (PMF.apply_ne_top _ _))
  have hLnn : ∀ θ, 0 ≤ L θ := fun θ => by rw [hLθ]; exact mul_nonneg (hπ θ).le ENNReal.toReal_nonneg
  set N1 := (ν Ψ (nodeSet p θ1 t1 [x])).toReal
  have hN1 : 0 < N1 := ENNReal.toReal_pos hpos1 (hfin _ _ hΨF hΨne)
  have hp1 : 0 < (p t1).toReal := ENNReal.toReal_pos hpt1 (PMF.apply_ne_top _ _)
  have hp : 0 < (p t).toReal := ENNReal.toReal_pos hpt (PMF.apply_ne_top _ _)
  have hcross : ∀ θ, n θ * (L θ1 * (p t1).toReal) = N1 * (L θ * (p t).toReal) := by
    intro θ
    have h := init_cross hν hind σ₀ s₀ hΨne θ θ1 t t1
    rw [hind.root, hind.root] at h
    have h' := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_mul] at h'
    rw [hLθ, hLθ]
    unfold Environment.π0
    simp only [n, N1]
    linear_combination h'
  set c : ℝ := N1 * (p t).toReal / (L θ1 * (p t1).toReal) with hc
  have hcpos : 0 < c := by positivity
  have hnc : ∀ θ, n θ = c * L θ := by
    intro θ
    have h := hcross θ
    have hd : 0 < L θ1 * (p t1).toReal := by positivity
    rw [hc]; field_simp; linear_combination h
  set s : Θ → ℝ := fun θ => (ν SI (nodeSet p θ t [x])).toReal with hs
  set W := (ν Ψ SI).toReal
  have hSIne : SI.Nonempty := ⟨P0, hP0⟩
  have hsW : ∀ θ, s θ * W = n θ := by
    intro θ
    rw [← ENNReal.toReal_mul, hν.chain _ SI Ψ (hNSI θ) hSIΨ hΨF hSIne]
  have hsum : ∑ θ, s θ = 1 := by
    simp only [s]
    rw [← ENNReal.toReal_sum (fun θ _ => hfin _ _ hSIF hSIne)]
    simp only [← cpsM_apply hν hSIF hSIne]
    rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
      fun P h1 h2 => hij (h1.2.1.symm.trans h2.2.1)) (fun _ _ => mset _)]
    have : (⋃ θ ∈ (Finset.univ : Finset Θ), nodeSet p θ t [x]) = SI := by
      ext P; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      constructor
      · rintro ⟨θ, hP⟩; exact hNSI θ hP
      · intro hP; exact ⟨P.θ, hP.1, rfl, hP.2.1, hP.2.2⟩
    rw [this, cpsM_apply, hν.supported _ hSIF hSIne, ENNReal.toReal_one]
  have hW : W = c * ∑ θ, L θ := by
    have : (∑ θ, s θ) * W = ∑ θ, n θ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun θ _ => hsW θ
    rw [hsum, one_mul] at this
    rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => hnc θ
  have hSL : 0 < ∑ θ, L θ :=
    lt_of_lt_of_le hL1 (Finset.single_le_sum (fun θ _ => hLnn θ) (Finset.mem_univ θ1))
  have hWpos : 0 < W := by rw [hW]; positivity
  show s θ = naiveLik E [x] θ / ∑ θ', naiveLik E [x] θ'
  have h1 := hsW θ
  rw [hnc, hW] at h1
  change s θ = L θ / ∑ θ', L θ'
  field_simp
  have hcne : c ≠ 0 := hcpos.ne'
  have := mul_left_cancel₀ hcne (by linear_combination h1 : c * (s θ * ∑ θ, L θ) = c * L θ)
  linarith
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
open Play
attribute [local instance] measPlay
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem senderInfo_sub (p : PMF ℕ) (t : ℕ) (h : Hist Θ) : senderInfo p t h ⊆ feasibleSet p :=
  fun P hP => hP.1
theorem node_sub_senderInfo (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeSet p θ t h ⊆ senderInfo p t h := fun P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩
theorem senderBelief_sum {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (t : ℕ) (h : Hist Θ) (hSI : (senderInfo p t h).Nonempty) :
    ∑ θ, senderBelief ν p t h θ = 1 := by
  set SI := senderInfo p t h
  have hSIF : SI ⊆ feasibleSet p := senderInfo_sub p t h
  unfold senderBelief
  rw [← ENNReal.toReal_sum (fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (cps_le_one hν hSIF hSI _))]
  simp only [← cpsM_apply hν hSIF hSI]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.2.1.symm.trans h2.2.1)) (fun _ _ => mset _)]
  have : (⋃ θ ∈ (Finset.univ : Finset Θ), nodeSet p θ t h) = SI := by
    ext P; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨θ, hP⟩; exact node_sub_senderInfo p θ t h hP
    · intro hP; exact ⟨P.θ, hP.1, rfl, hP.2.1, hP.2.2⟩
  rw [this, cpsM_apply, hν.supported _ hSIF hSI, ENNReal.toReal_one]
theorem eq_div_of_cross (a L : Θ → ℝ) (ha : ∑ θ, a θ = 1)
    (hc : ∀ θ θ', a θ * L θ' = a θ' * L θ) (hL : 0 < ∑ θ, L θ) (θ : Θ) :
    a θ = L θ / ∑ θ', L θ' := by
  rw [eq_div_iff hL.ne', Finset.mul_sum]
  calc ∑ θ', a θ * L θ' = ∑ θ', a θ' * L θ := Finset.sum_congr rfl fun θ' _ => hc θ θ'
    _ = (∑ θ', a θ') * L θ := (Finset.sum_mul _ _ _).symm
    _ = L θ := by rw [ha, one_mul]
theorem senderBelief_step_cross {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t)
    (hSI : (senderInfo p t (h ++ [(σ, s)])).Nonempty) (θ θ' : Θ) :
    ν (senderInfo p t (h ++ [(σ, s)])) (nodeSet p θ t (h ++ [(σ, s)])) * σ θ' s *
        ν (senderInfo p t h) (nodeSet p θ' t h) =
      ν (senderInfo p t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) * σ θ s *
        ν (senderInfo p t h) (nodeSet p θ t h) := by
  set h' := h ++ [(σ, s)]
  set SI := senderInfo p t h'
  set SI0 := senderInfo p t h
  have hSIF : SI ⊆ feasibleSet p := senderInfo_sub p t h'
  have hSI0F : SI0 ⊆ feasibleSet p := senderInfo_sub p t h
  have hsub : ∀ θ, nodeSet p θ t h' ⊆ nodeSet p θ t h := fun θ P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, (List.prefix_append h [(σ, s)]).trans hP.2.2.2⟩
  set X := nodeSet p θ t h
  set Y := nodeSet p θ' t h
  set X' := nodeSet p θ t h'
  set Y' := nodeSet p θ' t h'
  have hU : X' ∪ Y' ⊆ SI :=
    Set.union_subset (node_sub_senderInfo p θ t h') (node_sub_senderInfo p θ' t h')
  have hU0 : X ∪ Y ⊆ SI0 :=
    Set.union_subset (node_sub_senderInfo p θ t h) (node_sub_senderInfo p θ' t h)
  rcases Set.eq_empty_or_nonempty (X' ∪ Y') with hUe | hUne
  · have h1 : X' = ∅ := Set.subset_eq_empty Set.subset_union_left hUe
    have h2 : Y' = ∅ := Set.subset_eq_empty Set.subset_union_right hUe
    rw [h1, h2, hν.empty SI hSIF hSI, zero_mul, zero_mul, zero_mul, zero_mul]
  · have hSI0 : SI0.Nonempty := hUne.mono (hU.trans fun P hP =>
      ⟨hP.1, hP.2.1, (List.prefix_append h [(σ, s)]).trans hP.2.2⟩)
    have hV : (X ∪ Y).Nonempty := hUne.mono (Set.union_subset_union (hsub θ) (hsub θ'))
    have c1 := hν.chain X' (X' ∪ Y') SI Set.subset_union_left hU hSIF hUne
    have c2 := hν.chain Y' (X' ∪ Y') SI Set.subset_union_right hU hSIF hUne
    have c3 := hν.chain X (X ∪ Y) SI0 Set.subset_union_left hU0 hSI0F hV
    have c4 := hν.chain Y (X ∪ Y) SI0 Set.subset_union_right hU0 hSI0F hV
    have hodds := hind.odds_exp θ θ' t h σ s hne hlen
    unfold OddsCond at hodds
    rw [← c1, ← c2, ← c3, ← c4]
    calc ν (X' ∪ Y') X' * ν SI (X' ∪ Y') * σ θ' s * (ν (X ∪ Y) Y * ν SI0 (X ∪ Y))
        = (ν (X' ∪ Y') X' * σ θ' s * ν (X ∪ Y) Y) * (ν SI (X' ∪ Y') * ν SI0 (X ∪ Y)) := by
          ring
      _ = (ν (X' ∪ Y') Y' * σ θ s * ν (X ∪ Y) X) * (ν SI (X' ∪ Y') * ν SI0 (X ∪ Y)) := by
          rw [hodds]
      _ = _ := by ring
theorem naiveLik_append (E : Environment Θ A) (h : Hist Θ) (x : Experiment Θ × ℕ) (θ : Θ) :
    naiveLik E (h ++ [x]) θ = naiveLik E h θ * (x.1 θ x.2).toReal := by
  simp [naiveLik, List.map_append, List.prod_append, mul_assoc]
theorem naiveLik_sum_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < ∑ θ', naiveLik E h θ' :=
  lt_of_lt_of_le (naiveLik_pos E h θ hh)
    (Finset.single_le_sum (fun θ' _ => naiveLik_nonneg E h θ') (Finset.mem_univ θ))
theorem senderBelief_naive {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (t : ℕ) (h : Hist Θ) (hne : h ≠ []) (hSI : (senderInfo p t h).Nonempty) (θ : Θ) :
    senderBelief ν p t h θ = naiveBelief E h θ := by
  induction h using List.reverseRecOn generalizing θ with
  | nil => exact absurd rfl hne
  | append_singleton h0 y ih =>
    rcases eq_or_ne h0 [] with h0e | h0ne
    · subst h0e
      obtain ⟨σ₀, s₀⟩ := y
      exact senderBelief_init_naive hν hind σ₀ s₀ t hSI θ
    obtain ⟨σ, s⟩ := y
    obtain ⟨P0, hP0⟩ := hSI
    have hSI0 : (senderInfo p t h0).Nonempty :=
      ⟨P0, hP0.1, hP0.2.1, (List.prefix_append h0 [(σ, s)]).trans hP0.2.2⟩
    have hlen : h0.length ≤ t := by
      have h1 := hP0.1.2.2.1
      have h2 := hP0.2.2.length_le
      rw [hP0.2.1] at h1
      simp at h2
      omega
    have hIH : ∀ θ, senderBelief ν p t h0 θ = naiveBelief E h0 θ := fun θ => ih h0ne hSI0 θ
    have hpos : ∀ x ∈ h0 ++ [(σ, s)], x.1 P0.θ x.2 ≠ 0 := fun x hx =>
      hP0.1.2.2.2.1 x (hP0.2.2.subset hx)
    have hL0 : 0 < ∑ θ', naiveLik E h0 θ' :=
      naiveLik_sum_pos E h0 P0.θ (fun x hx => hpos x (List.mem_append_left _ hx))
    have hL : 0 < ∑ θ', naiveLik E (h0 ++ [(σ, s)]) θ' := naiveLik_sum_pos E _ P0.θ hpos
    have hfin : ∀ B C, B ⊆ feasibleSet p → B.Nonempty → ν B C ≠ ⊤ := fun B C hB hBn =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hBn C)
    have hSI' : (senderInfo p t (h0 ++ [(σ, s)])).Nonempty := ⟨P0, hP0⟩
    refine eq_div_of_cross (senderBelief ν p t (h0 ++ [(σ, s)])) _
      (senderBelief_sum hν t _ hSI') ?_ hL θ
    intro θ1 θ2
    have hc := congrArg ENNReal.toReal
      (senderBelief_step_cross hν hind t h0 σ s h0ne hlen hSI' θ1 θ2)
    simp only [ENNReal.toReal_mul] at hc
    have e1 := hIH θ1
    have e2 := hIH θ2
    unfold senderBelief at e1 e2 ⊢
    rw [e1, e2] at hc
    unfold naiveBelief at hc
    rw [naiveLik_append, naiveLik_append]
    have hne0 : (∑ θ', naiveLik E h0 θ') ≠ 0 := hL0.ne'
    field_simp at hc
    simp only at hc ⊢
    linear_combination hc
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem exp_naive_t (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) (hvLH : ∀ x, d.vL x ≤ d.vH x)
    {t : ℕ} (htop : IsTop d t) {h : Hist Θ} (hne : h ≠ []) (hpt : p t ≠ 0)
    (hl : h.length ≤ t + 1) (hS : (St h).Nonempty) (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h (naiveBelief E h) ≤
      contValueExp E (GD E d) (αD E p d) t h (naiveBelief E h) := by
  have hq := naiveBelief_simplex' E hS
  rcases Nat.lt_or_ge h.length (t + 1) with hlt | hge
  · refine (dev_le_t d E p H I hne hpt hl hS (hvLH _) σs').trans ?_
    by_cases hc : chainOut (ejAt E d) h = none
    · exact eq_ge_t_nc d E p H I Hd hvrev htop hpt (t - h.length) h hne (by omega) hS hc
    · exact eq_ge_chain d E p H I Hd htop hne hpt hl hS hc
  · exact exp_full d E p H I Hd hne hpt (by omega) _ hq.1
      (fun θ h0 => mem_St_of_naiveBelief E h0) σs'
theorem exp_condD (H : DomHyp E p d) (I : IdHyp d E p) (Hd : DiscHyp d E)
    (hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ) (hvLH : ∀ x, d.vL x ≤ d.vH x)
    (Hw : MixHyp d E) (t : ℕ) (h : Hist Θ) (hne : h ≠ []) (hSI : (senderInfo p t h).Nonempty)
    (σs' : SenderStrategy Θ) :
    contValueExp E σs' (αD E p d) t h (senderBelief (νD E p d) p t h) ≤
      contValueExp E (GD E d) (αD E p d) t h (senderBelief (νD E p d) p t h) := by
  have hb : senderBelief (νD E p d) p t h = naiveBelief E h :=
    funext (senderBelief_naive (νD_cps E p d) (νD_induced E p d) t h hne hSI)
  rw [hb]
  obtain ⟨P, hPF, hPt, hPpre⟩ := hSI
  have hS : (St h).Nonempty := ⟨P.θ, mem_St.2 fun z hz => hPF.2.2.2.1 z (hPpre.subset hz)⟩
  have hlen : h.length ≤ t + 1 := by
    have := hPpre.length_le; have := hPF.2.2.1; rw [hPt] at this; omega
  have hpt : p t ≠ 0 := by have := hPF.1; rwa [hPt] at this
  by_cases htop : IsTop d t
  · exact exp_naive_t d E p H I Hd hvrev hvLH htop hne hpt hlen hS σs'
  · exact exp_naive_n d E p H I Hd hvrev Hw htop hne hpt hlen hS σs'
end Dsn
end SelectiveDisclosure
end
section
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
end CavW
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace CavW
open Infra
variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
theorem trunc_le {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) (n : ℕ) :
    ∑ s ∈ Finset.range n, probOut μ e s * W (postOf μ e s) ≤
      Cv W μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s) := by
  classical
  set P := probOut μ e with hP
  have hP0 : ∀ s, 0 ≤ P s := probOut_nonneg hμ e
  set R := 1 - ∑ s ∈ Finset.range n, P s with hR
  have hjoint : ∀ θ, ∑ s ∈ Finset.range n, P s * postOf μ e s θ ≤ μ θ := by
    intro θ
    simp only [hP, probOut_mul_postOf hμ e]
    calc ∑ s ∈ Finset.range n, μ θ * (e θ s).toReal ≤ ∑' s, μ θ * (e θ s).toReal :=
          (summable_term μ e θ).sum_le_tsum _ fun s _ => mul_nonneg (hμ.1 θ) ENNReal.toReal_nonneg
      _ = μ θ := tsum_term μ e θ
  set rem : Θ → ℝ := fun θ => μ θ - ∑ s ∈ Finset.range n, P s * postOf μ e s θ with hrem
  have hrem0 : ∀ θ, 0 ≤ rem θ := fun θ => sub_nonneg.2 (hjoint θ)
  have hremsum : ∑ θ, rem θ = R := by
    simp only [hrem, hR, Finset.sum_sub_distrib, hμ.2]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hP, probOut_mul_postOf hμ e]
    rfl
  have hR0 : 0 ≤ R := by rw [← hremsum]; exact Finset.sum_nonneg fun θ _ => hrem0 θ
  set r : Θ → ℝ := if R = 0 then μ else fun θ => rem θ / R with hr
  have hrS : r ∈ stdSimplex ℝ Θ := by
    by_cases h0 : R = 0
    · simp only [hr, if_pos h0]; exact hμ
    · simp only [hr, if_neg h0]
      refine ⟨fun θ => div_nonneg (hrem0 θ) hR0, ?_⟩
      rw [← Finset.sum_div, hremsum, div_self h0]
  have hRr : ∀ θ, R * r θ = rem θ := by
    intro θ
    by_cases h0 : R = 0
    · simp only [hr, if_pos h0, h0, zero_mul]
      have : ∀ θ', rem θ' = 0 := fun θ' =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => hrem0 θ)).1 (hremsum.trans h0) θ' (by simp)
      exact (this θ).symm
    · simp only [hr, if_neg h0]; field_simp
  set b' : Option (Fin n) → Θ → ℝ := fun i => match i with
    | none => r
    | some j => if P j = 0 then μ else postOf μ e j with hb'
  set w' : Option (Fin n) → ℝ := fun i => match i with
    | none => R
    | some j => P j with hw'
  have hsplit := split_le_Cv hW hC hμ w' b'
    (fun i => by cases i with
      | none => exact hR0
      | some j => exact hP0 j)
    (by
      rw [Fintype.sum_option]
      simp only [hw']
      rw [Fin.sum_univ_eq_sum_range (fun s => P s) n, hR]; ring)
    (fun i => by cases i with
      | none => exact hrS
      | some j =>
        show (if P j = 0 then μ else postOf μ e j) ∈ stdSimplex ℝ Θ
        split_ifs with h
        · exact hμ
        · exact postOf_simplex hμ h)
    (fun θ => by
      rw [Fintype.sum_option]
      simp only [hw', hb']
      have e1 : ∀ j : Fin n, P j * (if P j = 0 then μ else postOf μ e j) θ =
          P j * postOf μ e j θ := fun j => by
        split_ifs with h
        · rw [h, zero_mul, zero_mul]
        · rfl
      simp only [e1]
      rw [Fin.sum_univ_eq_sum_range (fun s => P s * postOf μ e s θ) n, hRr θ, hrem]; ring)
  rw [Fintype.sum_option] at hsplit
  simp only [hw', hb'] at hsplit
  have e2 : ∀ j : Fin n, P j * W (if P j = 0 then μ else postOf μ e j) =
      P j * W (postOf μ e j) := fun j => by
    split_ifs with h
    · rw [h, zero_mul, zero_mul]
    · rfl
  simp only [e2] at hsplit
  rw [Fin.sum_univ_eq_sum_range (fun s => P s * W (postOf μ e s)) n] at hsplit
  have hWr : -C ≤ W r := (abs_le.1 (hC r hrS)).1
  nlinarith [mul_le_mul_of_nonneg_left hWr hR0]
theorem Cv_jensen {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) :
    ∑' s, probOut μ e s * W (postOf μ e s) ≤ Cv W μ := by
  have hsum : Summable fun s => probOut μ e s * W (postOf μ e s) :=
    Summable.of_norm_bounded ((summable_probOut μ e).mul_right C) fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hμ e s)]
      by_cases h : probOut μ e s = 0
      · rw [h]; simp
      · exact mul_le_mul_of_nonneg_left (hC _ (postOf_simplex hμ h)) (probOut_nonneg hμ e s)
  have h1 : Tendsto (fun n => ∑ s ∈ Finset.range n, probOut μ e s * W (postOf μ e s)) atTop
      (𝓝 (∑' s, probOut μ e s * W (postOf μ e s))) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => Cv W μ + C * (1 - ∑ s ∈ Finset.range n, probOut μ e s)) atTop
      (𝓝 (Cv W μ + C * (1 - 1))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_))
    rw [← tsum_probOut hμ e]
    exact (summable_probOut μ e).hasSum.tendsto_sum_nat
  have := le_of_tendsto_of_tendsto' h1 h2 (fun n => trunc_le hW hC hμ e n)
  simpa using this
end CavW
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace ExA
open Infra CavW
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable (E : Environment Θ A) (p : PMF ℕ)
theorem summable_probOut_mul' {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ)
    (e : Experiment Θ) {F : ℕ → ℝ} {C : ℝ} (hF : ∀ s, probOut μ e s ≠ 0 → |F s| ≤ C) :
    Summable fun s => probOut μ e s * F s := by
  refine Summable.of_norm_bounded ((Infra.summable_probOut μ e).mul_left C) fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Infra.probOut_nonneg hμ e s)]
  by_cases h : probOut μ e s = 0
  · rw [h]; simp
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hF s h) (Infra.probOut_nonneg hμ e s)
noncomputable def headVal (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (σ0 : Experiment Θ)
    (s : ℕ) : ℝ :=
  ∑' t, (p t).toReal * contValueExp E σs α t [(σ0, s)] (postOf E.π0 σ0 s)
theorem prior_simplex' : E.π0 ∈ stdSimplex ℝ Θ := by
  refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
  unfold Environment.π0
  rw [← ENNReal.toReal_sum (fun θ _ => PMF.apply_ne_top _ θ)]
  have := E.prior.tsum_coe
  rw [tsum_fintype] at this
  rw [this, ENNReal.toReal_one]
theorem payoff_decomp [Nonempty A] (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    senderPayoff E p σs α =
      expect σs.init (fun σ0 => ∑' s, probOut E.π0 σ0 s * headVal E p σs α σ0 s) := by
  have hπ := prior_simplex' E
  set R := recvValue E α
  have hR : Bdd R := bdd_recvValue E α
  set B := usBound E
  have hRb : ∀ h, |R h| ≤ B := fun h => abs_recvValue_le E α h
  set V : Θ → ℕ → Experiment Θ → ℕ → ℝ := fun θ t σ0 s => expect (σs.contExp θ t [(σ0, s)]) R
  have hVb : ∀ θ t σ0 s, |V θ t σ0 s| ≤ B := fun θ t σ0 s => abs_expect_le _ hRb
  rw [senderPayoff_eq]
  have hmarg : recvMarg E p σs = σs.init.bind fun σ0 => E.prior.bind fun θ =>
      (σ0 θ).bind fun s => p.bind fun t => σs.contExp θ t [(σ0, s)] := by
    unfold recvMarg SenderStrategy.recvLaw
    calc E.prior.bind (fun θ => p.bind fun t => σs.init.bind fun σ0 =>
            (σ0 θ).bind fun s => σs.contExp θ t [(σ0, s)])
        = E.prior.bind (fun θ => σs.init.bind fun σ0 => p.bind fun t =>
            (σ0 θ).bind fun s => σs.contExp θ t [(σ0, s)]) := by
          congr 1; funext θ; exact PMF.bind_comm _ _ _
      _ = σs.init.bind (fun σ0 => E.prior.bind fun θ => p.bind fun t =>
            (σ0 θ).bind fun s => σs.contExp θ t [(σ0, s)]) := PMF.bind_comm _ _ _
      _ = _ := by
          congr 1; funext σ0; congr 1; funext θ; exact PMF.bind_comm _ _ _
  rw [hmarg, expect_bind _ _ hR]
  refine expect_congr _ fun σ0 _ => ?_
  rw [expect_bind _ _ hR, expect_fintype]
  have hθ : ∀ θ, expect ((σ0 θ).bind fun s => p.bind fun t => σs.contExp θ t [(σ0, s)]) R =
      ∑' s, (σ0 θ s).toReal * ∑' t, (p t).toReal * V θ t σ0 s := by
    intro θ
    rw [expect_bind _ _ hR]
    have : ∀ s, expect (p.bind fun t => σs.contExp θ t [(σ0, s)]) R =
        ∑' t, (p t).toReal * V θ t σ0 s := fun s => by rw [expect_bind _ _ hR]; rfl
    simp only [this]; rfl
  simp only [hθ]
  have hX : ∀ θ s, |∑' t, (p t).toReal * V θ t σ0 s| ≤ B := fun θ s => by
    have := abs_expect_le p (f := fun t => V θ t σ0 s) (fun t => hVb θ t σ0 s)
    unfold expect at this; exact this
  have hsθ : ∀ θ, Summable fun s => (σ0 θ s).toReal * ∑' t, (p t).toReal * V θ t σ0 s :=
    fun θ => summable_mul (σ0 θ) ⟨B, hX θ⟩
  have e1 : ∑ θ, (E.prior θ).toReal * ∑' s, (σ0 θ s).toReal * ∑' t, (p t).toReal * V θ t σ0 s =
      ∑' s, ∑ θ, E.π0 θ * (σ0 θ s).toReal * ∑' t, (p t).toReal * V θ t σ0 s := by
    rw [Summable.tsum_finsetSum fun θ _ => ((hsθ θ).mul_left (E.π0 θ)).congr fun s => by ring]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← tsum_mul_left]; congr 1; funext s; unfold Environment.π0; ring
  rw [e1]
  congr 1; funext s
  unfold headVal contValueExp
  have e2 : ∀ θ, E.π0 θ * (σ0 θ s).toReal = probOut E.π0 σ0 s * postOf E.π0 σ0 s θ :=
    fun θ => (probOut_mul_postOf hπ σ0 s θ).symm
  have hst : ∀ θ, Summable fun t => (p t).toReal * V θ t σ0 s :=
    fun θ => summable_mul p ⟨B, fun t => hVb θ t σ0 s⟩
  calc ∑ θ, E.π0 θ * (σ0 θ s).toReal * ∑' t, (p t).toReal * V θ t σ0 s
      = ∑ θ, ∑' t, probOut E.π0 σ0 s * ((p t).toReal * (postOf E.π0 σ0 s θ * V θ t σ0 s)) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [e2 θ, ← tsum_mul_left]; congr 1; funext t; ring
    _ = ∑' t, ∑ θ, probOut E.π0 σ0 s * ((p t).toReal * (postOf E.π0 σ0 s θ * V θ t σ0 s)) := by
        rw [Summable.tsum_finsetSum fun θ _ =>
          ((hst θ).mul_left (probOut E.π0 σ0 s * postOf E.π0 σ0 s θ)).congr fun t => by ring]
    _ = _ := by
        rw [← tsum_mul_left]; congr 1; funext t
        rw [← Finset.mul_sum, ← Finset.mul_sum]
theorem postOf_abs_sum (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) (s : ℕ) :
    (∀ θ, 0 ≤ postOf μ e s θ) ∧ ∑ θ, postOf μ e s θ ≤ 1 := by
  by_cases h : probOut μ e s = 0
  · have h0 : ∀ θ, postOf μ e s θ = 0 := fun θ => by
      unfold postOf; rw [show ∑ θ', μ θ' * (e θ' s).toReal = probOut μ e s from rfl, h, div_zero]
    simp [h0]
  · have := postOf_simplex hμ h
    exact ⟨this.1, this.2.le⟩
theorem abs_cVE_le [Nonempty A] (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (t : ℕ)
    (h : Hist Θ) {b : Θ → ℝ} (hb0 : ∀ θ, 0 ≤ b θ) (hb1 : ∑ θ, b θ ≤ 1) :
    |contValueExp E σs α t h b| ≤ usBound E := by
  unfold contValueExp
  calc |∑ θ, b θ * expect (σs.contExp θ t h) (recvValue E α)|
      ≤ ∑ θ, b θ * usBound E := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun θ _ => by
          rw [abs_mul, abs_of_nonneg (hb0 θ)]
          exact mul_le_mul_of_nonneg_left (abs_expect_le _ (abs_recvValue_le E α)) (hb0 θ))
    _ ≤ usBound E := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => abs_nonneg _) hb1
theorem abs_headVal_le [Nonempty A] (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (σ0 : Experiment Θ) (s : ℕ) : |headVal E p σs α σ0 s| ≤ usBound E := by
  have hπ := prior_simplex' E
  obtain ⟨h0, h1⟩ := postOf_abs_sum E.π0 hπ σ0 s
  have := abs_expect_le p (f := fun t => contValueExp E σs α t [(σ0, s)] (postOf E.π0 σ0 s))
    (fun t => abs_cVE_le E σs α t _ h0 h1)
  unfold expect at this; exact this
theorem payoff_pure [Nonempty A] (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) {σ0 : Experiment Θ}
    (hinit : σs.init = PMF.pure σ0) :
    senderPayoff E p σs α = ∑' s, probOut E.π0 σ0 s * headVal E p σs α σ0 s := by
  rw [payoff_decomp, hinit, expect_pure]
end ExA
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
theorem naiveBelief_head (x : Experiment Θ × ℕ) : naiveBelief E [x] = postOf E.π0 x.1 x.2 := by
  funext θ
  simp [naiveBelief, naiveLik, postOf]
theorem St_head_ne {σ0 : Experiment Θ} {s : ℕ} (hP : probOut E.π0 σ0 s ≠ 0) :
    (St [(σ0, s)]).Nonempty := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  refine ⟨θ, mem_St.2 fun z hz => ?_⟩
  rw [List.mem_singleton.1 hz]
  intro h0
  exact hθ (by simp [h0])
structure SeqHyp : Prop where
  H : DomHyp E p d
  I : IdHyp d E p
  Hd : DiscHyp d E
  hvrev : ∀ x θ, St [x] = {θ} → d.vL x = E.uState θ
  hvLH : ∀ x, d.vL x ≤ d.vH x
  Hw : MixHyp d E
  hlx : ∀ x, (recvInfo p [x]).Nonempty → ∀ a, d.lx x a ≠ 0 →
    a ∈ E.Astar (recvBelief (νD E p d) p [x])
theorem headVal_le (S : SeqHyp d E p) (σs' : SenderStrategy Θ) {σ0 : Experiment Θ} {s : ℕ}
    (hP : probOut E.π0 σ0 s ≠ 0) :
    headVal E p σs' (αD E p d) σ0 s ≤ headVal E p (GD E d) (αD E p d) σ0 s := by
  have hπ := prior_simplex' E
  obtain ⟨h0, h1⟩ := postOf_abs_sum E.π0 hπ σ0 s
  have hS := St_head_ne E hP
  unfold headVal
  refine Summable.tsum_le_tsum (fun t => ?_)
    (summable_mul p ⟨_, fun t => abs_cVE_le E σs' (αD E p d) t _ h0 h1⟩)
    (summable_mul p ⟨_, fun t => abs_cVE_le E (GD E d) (αD E p d) t _ h0 h1⟩)
  by_cases hpt : p t = 0
  · simp [hpt]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hb := naiveBelief_head E (σ0, s)
  simp only at hb
  rw [← hb]
  by_cases htop : IsTop d t
  · exact exp_naive_t d E p S.H S.I S.Hd S.hvrev S.hvLH htop (by simp) hpt (by simp) hS σs'
  · exact exp_naive_n d E p S.H S.I S.Hd S.hvrev S.Hw htop (by simp) hpt (by simp) hS σs'
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ)
noncomputable def typeBound (x : Experiment Θ × ℕ) (t : ℕ) (b : Θ → ℝ) : ℝ := by
  classical
  exact if t = 0 then d.vL x else if IsTop d t then Gt E d x t [x] b else Gn E d x t [x] b
theorem cVE_head (S : SeqHyp d E p) {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) {t : ℕ}
    (hpt : p t ≠ 0) :
    contValueExp E (GD E d) (αD E p d) t [x] (naiveBelief E [x]) =
      typeBound d E x t (naiveBelief E [x]) := by
  classical
  have hq := naiveBelief_simplex' E hS
  have hne : ([x] : Hist Θ) ≠ [] := by simp
  unfold typeBound
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_pos rfl]
    unfold contValueExp
    have hc : ∀ θ, (GD E d).contExp θ 0 [x] = PMF.pure [x] := by
      intro θ
      rw [contExp_full (GD E d) θ (by simp)]
      unfold SenderStrategy.contDisc
      show (discD E d 0 [x]).map (disclosed [x]) = _
      unfold discD
      rw [if_pos (by simp), PMF.pure_map]
      simp [disclosed]
    obtain ⟨θ0, hθ0⟩ := hS
    have hv : recvValue E (αD E p d) [x] = d.vL x := by
      have := S.I.hHead x (by
        have := recv_nonempty_of p hpt hne (by simp) hθ0 ∅
        simpa [disclosed] using this)
      exact this
    simp only [hc, expect_pure, hv]
    rw [← Finset.sum_mul, hq.2, one_mul]
  rw [if_neg ht0]
  have hl : ([x] : Hist Θ).length ≤ t := by simp; omega
  by_cases htop : IsTop d t
  · rw [if_pos htop]
    refine le_antisymm ?_ ?_
    · exact dev_le_t d E p S.H S.I hne hpt (by omega) hS (S.hvLH _) (GD E d)
    · exact eq_ge_t_nc d E p S.H S.I S.Hd S.hvrev htop hpt (t - 1) [x] hne (by simp; omega) hS
        (chainOut_single E d.Jf x)
  · rw [if_neg htop]
    have hnt : ∀ N, d.Ntop = some N → t < N := by
      intro N hN
      rcases Nat.lt_trichotomy t N with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hN) htop
      · exact absurd (S.H.hmax N hN t h1) hpt
    refine le_antisymm (dev_le_n d E p S.H S.I hne hpt (by omega) hS hnt (GD E d)) ?_
    by_cases hmix : ¬ Revealed [x] → ¬ (([x] : Hist Θ).length = 1 ∧ t = d.m (hd [x]))
    · exact eq_ge_n d E p S.H S.I S.Hd S.hvrev htop hne hpt hl hS hmix
    · push_neg at hmix
      obtain ⟨hnr, -, ht⟩ := hmix
      obtain ⟨hw0, hw1, hw⟩ := S.Hw x
      exact eq_ge_head_mix d E p S.H S.I S.Hd S.hvrev htop hpt hS hnr
        (by have : d.m (hd [x]) = d.m x := rfl; omega) ht hw0 hw1 hw
theorem headVal_eq (S : SeqHyp d E p) {σ0 : Experiment Θ} {s : ℕ}
    (hP : probOut E.π0 σ0 s ≠ 0) :
    headVal E p (GD E d) (αD E p d) σ0 s =
      ∑' t, (p t).toReal * typeBound d E (σ0, s) t (postOf E.π0 σ0 s) := by
  unfold headVal
  congr 1; funext t
  by_cases hpt : p t = 0
  · simp [hpt]
  have hb := naiveBelief_head E (σ0, s)
  simp only at hb
  rw [← hb, cVE_head d E p S (St_head_ne E hP) hpt]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
structure HeadData (Θ : Type u) (A : Type v) where
  m : ℕ
  l : PMF A
  vH : ℝ
  cL : Θ → ℝ
  wI : ℝ
  th0 : Θ
  J0 : Θ → Option A → ℝ
variable (E : Environment Θ A)
noncomputable def lval (l : PMF A) : ℝ := ∑ a, (l a).toReal * E.us a
open Classical in
noncomputable def optJ (v : ℝ) (b : Θ → ℝ) : Θ → Option A → ℝ :=
  if h : ∃ J ∈ LP.jointSet E b, LP.lpObj E v J = LP.lpVal E v b then Classical.choose h else 0
theorem optJ_spec {v : ℝ} {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    optJ E v b ∈ LP.jointSet E b ∧ LP.lpObj E v (optJ E v b) = LP.lpVal E v b := by
  classical
  have h := LP.exists_opt E v hb
  unfold optJ; rw [dif_pos h]; exact Classical.choose_spec h
noncomputable def mkD0 (σ0 : Experiment Θ) (Ntop : Option ℕ)
    (H : Experiment Θ × ℕ → HeadData Θ A) : DData Θ A where
  σ0 := σ0
  Ntop := Ntop
  m x := (H x).m
  vL x := lval E (H x).l
  vH x := (H x).vH
  cL x := (H x).cL
  wI x := (H x).wI
  th0 x := (H x).th0
  Jf _ := 0
  lx x := (H x).l
noncomputable def mkD (σ0 : Experiment Θ) (Ntop : Option ℕ)
    (H : Experiment Θ × ℕ → HeadData Θ A) : DData Θ A :=
  { mkD0 E σ0 Ntop H with
    Jf := fun h => if h.length = 1 then (H (hd h)).J0
      else optJ E (vJ (mkD0 E σ0 Ntop H) h) (naiveBelief E h) }
variable {E} {σ0 : Experiment Θ} {Ntop : Option ℕ} {H : Experiment Θ × ℕ → HeadData Θ A}
theorem vJ_mkD (h : Hist Θ) : vJ (mkD E σ0 Ntop H) h = vJ (mkD0 E σ0 Ntop H) h := rfl
theorem hJopt_mkD
    (hhead : ∀ x, (St [x]).Nonempty → (H x).J0 ∈ LP.jointSet E (naiveBelief E [x]) ∧
      LP.lpObj E (vJ (mkD0 E σ0 Ntop H) [x]) (H x).J0 =
        LP.lpVal E (vJ (mkD0 E σ0 Ntop H) [x]) (naiveBelief E [x]))
    (h : Hist Θ) (hS : (St h).Nonempty) :
    (mkD E σ0 Ntop H).Jf h ∈ LP.jointSet E (naiveBelief E h) ∧
      LP.lpObj E (vJ (mkD E σ0 Ntop H) h) ((mkD E σ0 Ntop H).Jf h) =
        LP.lpVal E (vJ (mkD E σ0 Ntop H) h) (naiveBelief E h) := by
  rw [vJ_mkD]
  show (if h.length = 1 then (H (hd h)).J0 else _) ∈ _ ∧ LP.lpObj E _ (if h.length = 1 then _ else _) = _
  split_ifs with hl
  · obtain ⟨x, rfl⟩ : ∃ x, h = [x] := by
      match h, hl with
      | [x], _ => exact ⟨x, rfl⟩
    exact hhead x hS
  · exact optJ_spec E (naiveBelief_simplex' E hS).1
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace SelectiveDisclosure
namespace Dsn
open Classical in
noncomputable def NtopOf (p : PMF ℕ) : Option ℕ :=
  if h : ∃ N, ∀ t, N < t → p t = 0 then some (Nat.find h) else none
theorem NtopOf_max (p : PMF ℕ) : ∀ N, NtopOf p = some N → ∀ t, N < t → p t = 0 := by
  classical
  intro N hN t ht
  unfold NtopOf at hN
  split_ifs at hN with h
  · obtain rfl := Option.some.inj hN
    exact Nat.find_spec h t ht
theorem NtopOf_pos (p : PMF ℕ) : ∀ N, NtopOf p = some N → p N ≠ 0 := by
  classical
  intro N hN
  unfold NtopOf at hN
  split_ifs at hN with h
  obtain rfl := Option.some.inj hN
  by_contra h0
  rcases Nat.eq_zero_or_pos (Nat.find h) with hz | hpos
  ·
    have hall : ∀ t, p t = 0 := fun t => by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [← hz]; exact h0
      · exact Nat.find_spec h t (by omega)
    have := p.tsum_coe
    simp [hall] at this
  · have hmin := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    push_neg at hmin
    obtain ⟨t, ht1, ht2⟩ := hmin
    have : t = Nat.find h := by
      by_contra hne
      exact ht2 (Nat.find_spec h t (by omega))
    exact ht2 (this ▸ h0)
theorem NtopOf_above (p : PMF ℕ) {t : ℕ} (hpt : p t ≠ 0) (hne : NtopOf p ≠ some t) :
    ∃ τ, p τ ≠ 0 ∧ t + 1 ≤ τ := by
  classical
  by_cases h : ∃ N, ∀ t, N < t → p t = 0
  · have hN : NtopOf p = some (Nat.find h) := by unfold NtopOf; rw [dif_pos h]
    refine ⟨Nat.find h, NtopOf_pos p _ hN, ?_⟩
    have h1 : t ≤ Nat.find h := by
      by_contra hlt; exact hpt (Nat.find_spec h t (by omega))
    have h2 : t ≠ Nat.find h := fun he => hne (he ▸ hN)
    omega
  · push_neg at h
    obtain ⟨τ, h1, h2⟩ := h t
    exact ⟨τ, h2, h1⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
open Classical in
theorem revW_m0 {x : Experiment Θ × ℕ} (hm : d.m x = 0) (hnr : ¬ Revealed [x]) :
    revW d E p x = ∑' t, if t = 0 ∨ IsTop d t then 0 else p t := by
  unfold revW
  refine tsum_congr fun t => ?_
  split_ifs with h
  · rfl
  · push_neg at h
    have hneed := need_single d x
    have hc : chainOut (ejAt E d) [x] = none := chainOut_single' _ x
    have hl : ([x] : Hist Θ).length = 1 := rfl
    have hn : nextD E d t [x] = PMF.pure (some revE) := by
      unfold nextD
      rw [if_neg (by rw [hl]; omega), if_neg (fun h' => h'.2 hc), if_neg hnr, if_neg h.2,
        if_pos (by rw [hneed, hm])]
    rw [hn, PMF.pure_apply, if_pos rfl, mul_one]
open Classical in
theorem topW_m0 {x : Experiment Θ × ℕ} (hm : d.m x = 0) (hnr : ¬ Revealed [x]) :
    topW d E p x = ∑' t, if t = 0 ∨ ¬ IsTop d t then 0 else p t := by
  unfold topW
  refine tsum_congr fun t => ?_
  split_ifs with h
  · rfl
  · push_neg at h
    have hneed := need_single d x
    have hc : chainOut (ejAt E d) [x] = none := chainOut_single' _ x
    have hl : ([x] : Hist Θ).length = 1 := rfl
    have hn : nextD E d t [x] = PMF.pure (some (ejAt E d [x])) := by
      unfold nextD
      rw [if_neg (by rw [hl]; omega), if_neg (fun h' => h'.2 hc), if_neg hnr, if_pos h.2,
        if_pos (by rw [hneed, hm])]
    rw [hn, PMF.pure_apply, if_pos rfl, mul_one]
open Classical in
theorem revW_le_one (x : Experiment Θ × ℕ) : revW d E p x ≤ 1 := by
  rw [← PMF.tsum_coe p]
  refine ENNReal.tsum_le_tsum fun t => ?_
  split_ifs
  · exact bot_le
  · calc _ ≤ p t * 1 := by gcongr; exact PMF.coe_le_one _ _
      _ = p t := mul_one _
open Classical in
theorem topW_le_one (x : Experiment Θ × ℕ) : topW d E p x ≤ 1 := by
  rw [← PMF.tsum_coe p]
  refine ENNReal.tsum_le_tsum fun t => ?_
  split_ifs
  · exact bot_le
  · calc _ ≤ p t * 1 := by gcongr; exact PMF.coe_le_one _ _
      _ = p t := mul_one _
theorem WHD_toReal {x : Experiment Θ × ℕ}
    (hJ : d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x])) (hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1)
    (hZ : 0 < ∑ θ, naiveLik E [x] θ) (θ : Θ) :
    (E.prior θ * WHD d E p x θ).toReal = (∑ θ, naiveLik E [x] θ) *
      numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal (naiveBelief E [x]) (d.cL x)
        (d.Jf [x]) θ := by
  set Z := ∑ θ, naiveLik E [x] θ
  have hnl : (E.prior θ).toReal * (lik θ [x]).toReal = naiveLik E [x] θ := by
    rw [lik_toReal]; rfl
  have hpm : revW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (revW_le_one d E p x)
  have htm : topW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (topW_le_one d E p x)
  have hej : ejAt E d [x] θ (ocode Θ (none : Option A)) ≠ ⊤ := PMF.apply_ne_top _ _
  unfold WHD
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul, hnl,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top⟩) (ENNReal.mul_ne_top htm hej),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc θ).1]
  have hnn : 0 ≤ naiveLik E [x] θ := by
    unfold naiveLik
    exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
  rcases hnn.lt_or_eq with hpos | hzero
  · have hb : 0 < naiveBelief E [x] θ := div_pos hpos hZ
    rw [show ejAt E d [x] θ (ocode Θ (none : Option A)) = _ from
      ejE_apply_ocode hb (hJ.1 θ) (hJ.2.1 θ) none,
      ENNReal.toReal_ofReal (div_nonneg (hJ.1 θ none) hb.le)]
    unfold numB
    have hnb : naiveBelief E [x] θ = naiveLik E [x] θ / Z := rfl
    rw [hnb] at hb ⊢
    field_simp
  · have hb : naiveBelief E [x] θ = 0 := by
      show naiveLik E [x] θ / Z = 0; rw [← hzero, zero_div]
    have hJn : d.Jf [x] θ none = 0 :=
      le_antisymm (hb ▸ LP.jointSet_bound E hJ θ none) (hJ.1 θ none)
    unfold numB
    rw [← hzero, hb, hJn]; ring
theorem recvBelief_headD_real (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1)
    (hJ : d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x])) (hZ : 0 < ∑ θ, naiveLik E [x] θ)
    (hpos : 0 < ∑ θ, numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal
      (naiveBelief E [x]) (d.cL x) (d.Jf [x]) θ) (θ : Θ) :
    recvBelief (νD E p d) p [x] θ =
      numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal (naiveBelief E [x]) (d.cL x)
        (d.Jf [x]) θ / ∑ θ', numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal
          (naiveBelief E [x]) (d.cL x) (d.Jf [x]) θ' := by
  have hfin : ∀ θ, E.prior θ * WHD d E p x θ ≠ ⊤ := by
    intro θ
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (lik_ne_top θ _) ?_)
    have hpm : revW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (revW_le_one d E p x)
    have htm : topW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (topW_le_one d E p x)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top hpm ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top htm (PMF.apply_ne_top _ _)⟩
  have hsum : (∑ θ, E.prior θ * WHD d E p x θ).toReal = (∑ θ, naiveLik E [x] θ) *
      ∑ θ, numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal (naiveBelief E [x])
        (d.cL x) (d.Jf [x]) θ := by
    rw [ENNReal.toReal_sum (fun θ _ => hfin θ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => WHD_toReal d E p hJ hc hZ θ
  have hW : ∑ θ, E.prior θ * WHD d E p x θ ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hsum
    exact (mul_pos hZ hpos).ne' hsum.symm
  rw [recvBelief_headD d E p H hnr hc hW θ, ENNReal.toReal_div, hsum,
    WHD_toReal d E p hJ hc hZ θ, mul_div_mul_left _ _ hZ.ne']
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A]
def FPprop (p0 pm pN : ℝ) (b : Θ → ℝ) (l : A → ℝ) (c : Θ → ℝ) (J : Θ → Option A → ℝ) : Prop :=
  J ∈ LP.jointSet E b ∧ (∀ a, l a ≠ 0 → a ∈ E.Astar (betaB p0 pm pN b c J)) ∧
    (∀ J' ∈ LP.jointSet E b, LP.lpObj E (∑ a, l a * E.us a) J' ≤ LP.lpObj E (∑ a, l a * E.us a) J)
def FPbasic (l : A → ℝ) (c : Θ → ℝ) : Prop :=
  (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧ (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧
    (∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1) ∧ (∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0)
theorem fpD_exists {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) :
    ∃ q : (A → ℝ) × (Θ → ℝ) × (Θ → Option A → ℝ),
      FPbasic E q.1 q.2.1 ∧ FPprop E p0 pm pN b q.1 q.2.1 q.2.2 := by
  have hf : Continuous fun q : ℝ × (Θ → Option A → ℝ) => LP.lpObj E q.1 q.2 := by
    unfold LP.lpObj
    refine continuous_finset_sum _ fun θ _ => continuous_finset_sum _ fun o _ => ?_
    refine (show Continuous fun q : ℝ × (Θ → Option A → ℝ) => q.2 θ o by fun_prop).mul ?_
    cases o with
    | none => simp only [LP.val]; exact continuous_fst
    | some a => simp only [LP.val]; exact continuous_const
  obtain ⟨l, c, J, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    FixedPt2.continuation_fixed_point2 E (LP.jointSet E b)
      ⟨_, LP.concealJ_mem E hb.1⟩ (LP.isCompact_jointSet E _)
      (LP.convex_jointSet E _) (fun v J => LP.lpObj E v J) hf
      (fun v => lpObj_concave E v _) (fun c J => betaB p0 pm pN b c J)
      (betaB_cont hp0 hpm hpN hb) E.uState
  exact ⟨(l, c, J), ⟨h1, h2, h3, h6, h7⟩, h4, h5, h8⟩
open Classical in
noncomputable def fpDefault : (A → ℝ) × (Θ → ℝ) × (Θ → Option A → ℝ) :=
  (Pi.single (Classical.arbitrary A) 1,
    fun θ => if E.uState θ < E.us (Classical.arbitrary A) then 1 else 0, 0)
theorem fpDefault_basic : FPbasic E (fpDefault E).1 (fpDefault E).2.1 := by
  classical
  have hv : ∑ a, (fpDefault E).1 a * E.us a = E.us (Classical.arbitrary A) := by
    simp [fpDefault, Pi.single_apply]
  refine ⟨fun a => ?_, by simp [fpDefault], fun θ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · simp only [fpDefault, Pi.single_apply]; split_ifs <;> norm_num
  · simp only [fpDefault]; split_ifs <;> norm_num
  · rw [hv] at hθ; simp only [fpDefault]; rw [if_pos hθ]
  · rw [hv] at hθ; simp only [fpDefault]; rw [if_neg (not_lt.2 hθ.le)]
open Classical in
noncomputable def fpData (p0 pm pN : ℝ) (b : Θ → ℝ) : (A → ℝ) × (Θ → ℝ) × (Θ → Option A → ℝ) :=
  if h : ∃ q : (A → ℝ) × (Θ → ℝ) × (Θ → Option A → ℝ),
      FPbasic E q.1 q.2.1 ∧ FPprop E p0 pm pN b q.1 q.2.1 q.2.2 then Classical.choose h
  else fpDefault E
theorem fpData_basic (p0 pm pN : ℝ) (b : Θ → ℝ) :
    FPbasic E (fpData E p0 pm pN b).1 (fpData E p0 pm pN b).2.1 := by
  unfold fpData
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact fpDefault_basic E
theorem fpData_spec {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) :
    FPprop E p0 pm pN b (fpData E p0 pm pN b).1 (fpData E p0 pm pN b).2.1
      (fpData E p0 pm pN b).2.2 := by
  have h := fpD_exists E hp0 hpm hpN hb
  unfold fpData
  rw [dif_pos h]
  exact (Classical.choose_spec h).2
open Classical in
noncomputable def toPMF (l : A → ℝ) : PMF A :=
  if h : ∑ a, ENNReal.ofReal (l a) = 1 then PMF.ofFintype (fun a => ENNReal.ofReal (l a)) h
  else PMF.pure (Classical.arbitrary A)
theorem toPMF_toReal {l : A → ℝ} (h0 : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1) (a : A) :
    (toPMF l a).toReal = l a := by
  have hs : ∑ a, ENNReal.ofReal (l a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => h0 a), h1, ENNReal.ofReal_one]
  unfold toPMF
  rw [dif_pos hs, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 a)]
theorem toPMF_ne {l : A → ℝ} (h0 : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1) {a : A}
    (h : toPMF l a ≠ 0) : l a ≠ 0 := by
  intro hz; apply h
  have := toPMF_toReal h0 h1 a
  rw [hz, ENNReal.toReal_eq_zero_iff] at this
  exact this.resolve_right (PMF.apply_ne_top _ _)
theorem lval_toPMF {l : A → ℝ} (h0 : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1) :
    lval E (toPMF l) = ∑ a, l a * E.us a := by
  unfold lval; simp_rw [toPMF_toReal h0 h1]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A] (p : PMF ℕ) (Ntop : Option ℕ)
open Classical in
noncomputable def RmE : ℝ := (∑' t, if t = 0 ∨ Ntop = some t then 0 else p t).toReal
open Classical in
noncomputable def RtE : ℝ := (∑' t, if t = 0 ∨ ¬ Ntop = some t then 0 else p t).toReal
open Classical in
noncomputable def thr (v : ℝ) (θ : Θ) : ℝ := if E.uState θ < v then 1 else 0
open Classical in
noncomputable def rec0 (x : Experiment Θ × ℕ) : HeadData Θ A :=
  if hr : Revealed [x] then
    { m := 0, l := PMF.pure (bestU E (Pi.single (Classical.choose hr) 1)),
      vH := E.us (bestU E (Pi.single (Classical.choose hr) 1)),
      cL := thr E (E.us (bestU E (Pi.single (Classical.choose hr) 1))), wI := 0,
      th0 := Classical.choose hr,
      J0 := optJ E (E.us (bestU E (Pi.single (Classical.choose hr) 1))) (naiveBelief E [x]) }
  else
    { m := 0, l := toPMF (fpData E (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])).1,
      vH := ∑ a, (fpData E (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])).1 a * E.us a,
      cL := (fpData E (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])).2.1, wI := 0,
      th0 := thG E [x],
      J0 := (fpData E (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])).2.2 }
theorem lval_pure (a : A) : lval E (PMF.pure a) = E.us a := by
  classical
  unfold lval
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp
structure RecOK (x : Experiment Θ × ℕ) (r : HeadData Θ A) : Prop where
  hm : r.m = 0
  hc : ∀ θ, 0 ≤ r.cL θ ∧ r.cL θ ≤ 1
  hfp1 : ∀ θ, E.uState θ < lval E r.l → r.cL θ = 1
  hfp0 : ∀ θ, lval E r.l < E.uState θ → r.cL θ = 0
  hvH : r.vH = lval E r.l
  hw : r.wI = 0
  hrev : ∀ θ, St [x] = {θ} → lval E r.l = E.uState θ ∧ r.l = PMF.pure (bestU E (Pi.single θ 1))
  hJ : (St [x]).Nonempty → r.J0 ∈ LP.jointSet E (naiveBelief E [x]) ∧
    LP.lpObj E (lval E r.l) r.J0 = LP.lpVal E (lval E r.l) (naiveBelief E [x])
  hfix : p 0 ≠ 0 → ¬ Revealed [x] → (St [x]).Nonempty →
    r.J0 ∈ LP.jointSet E (naiveBelief E [x]) ∧
    ∀ a, r.l a ≠ 0 → a ∈ E.Astar (betaB (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])
      r.cL r.J0)
theorem lpObj_opt_eq' {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b)
    (hopt : ∀ J' ∈ LP.jointSet E b, LP.lpObj E v J' ≤ LP.lpObj E v J) :
    LP.lpObj E v J = LP.lpVal E v b :=
  le_antisymm (LP.le_lpVal E hJ) (csSup_le ⟨_, J, hJ, rfl⟩ (by
    rintro _ ⟨J', hJ', rfl⟩; exact hopt J' hJ'))
theorem RmE_nonneg : 0 ≤ RmE p Ntop := ENNReal.toReal_nonneg
theorem RtE_nonneg : 0 ≤ RtE p Ntop := ENNReal.toReal_nonneg
theorem rec0_ok (hp0 : p 0 ≠ 0) (x : Experiment Θ × ℕ) : RecOK E p Ntop x (rec0 E p Ntop x) := by
  classical
  by_cases hr : Revealed [x]
  · have hθ : St [x] = {Classical.choose hr} := Classical.choose_spec hr
    set θ0 := Classical.choose hr
    set a := bestU E (Pi.single θ0 1)
    have hr0 : rec0 E p Ntop x =
        { m := 0, l := PMF.pure a, vH := E.us a, cL := thr E (E.us a), wI := 0, th0 := θ0,
          J0 := optJ E (E.us a) (naiveBelief E [x]) } := by
      unfold rec0; rw [dif_pos hr]
    rw [hr0]
    have hlv : lval E (PMF.pure a) = E.us a := lval_pure E a
    refine ⟨rfl, fun θ => ?_, fun θ h => ?_, fun θ h => ?_, hlv.symm, rfl, fun θ h => ?_,
      fun hS => ?_, fun _ h => absurd hr h⟩
    · simp only [thr]; split_ifs <;> norm_num
    · simp only [thr]; rw [if_pos (hlv ▸ h)]
    · simp only [thr]; rw [if_neg (not_lt.2 (hlv ▸ h).le)]
    · have : θ0 = θ := Finset.singleton_inj.1 (hθ.symm.trans h)
      refine ⟨?_, by show PMF.pure a = _; rw [← this]⟩
      rw [hlv, ← this]; exact us_bestU E _
    · rw [hlv]; exact optJ_spec E (naiveBelief_simplex' E hS).1
  · set q := fpData E (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])
    have hr0 : rec0 E p Ntop x =
        { m := 0, l := toPMF q.1, vH := ∑ a, q.1 a * E.us a, cL := q.2.1, wI := 0,
          th0 := thG E [x], J0 := q.2.2 } := by
      unfold rec0; rw [dif_neg hr]
    rw [hr0]
    obtain ⟨h0, h1, hc, hf1, hf0⟩ := fpData_basic E (p 0).toReal (RmE p Ntop) (RtE p Ntop)
      (naiveBelief E [x])
    have hlv : lval E (toPMF q.1) = ∑ a, q.1 a * E.us a := lval_toPMF E h0 h1
    refine ⟨rfl, hc, fun θ h => hf1 θ (hlv ▸ h), fun θ h => hf0 θ (hlv ▸ h), hlv.symm, rfl,
      fun θ h => absurd ⟨θ, h⟩ hr, fun hS => ?_, fun hp0 _ hS => ?_⟩
    · have hs := fpData_spec E (ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)) (RmE_nonneg p Ntop)
        (RtE_nonneg p Ntop) (naiveBelief_simplex' E hS)
      rw [hlv]
      exact ⟨hs.1, lpObj_opt_eq' E hs.1 hs.2.2⟩
    · have hs := fpData_spec E (ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)) (RmE_nonneg p Ntop)
        (RtE_nonneg p Ntop) (naiveBelief_simplex' E hS)
      exact ⟨hs.1, fun a ha => hs.2.1 a (toPMF_ne h0 h1 ha)⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable {E : Environment Θ A} [Nonempty A] {p : PMF ℕ} {σ0 : Experiment Θ}
  {H : Experiment Θ × ℕ → HeadData Θ A}
theorem vJ_m0 {d : DData Θ A} {h : Hist Θ} (hm : d.m (hd h) = 0) : vJ d h = d.vL (hd h) := by
  unfold vJ; rw [if_neg (by omega)]
theorem St_nonempty_of_suppIn' {h : Hist Θ} {μ : Θ → ℝ} (hμ : SuppIn (St h) μ) :
    (St h).Nonempty := by
  obtain ⟨⟨h0, h1⟩, hs⟩ := hμ
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have : ∀ θ, μ θ = 0 := fun θ => by
    by_contra hθ; have := hs θ hθ; rw [hc] at this; simp at this
  simp [this] at h1
theorem numB_sum_pos' {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {q : Θ → ℝ}
    (hq : q ∈ stdSimplex ℝ Θ) {c : Θ → ℝ} (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1)
    {J : Θ → Option A → ℝ} (hJ : ∀ θ, 0 ≤ J θ none) :
    0 < ∑ θ, numB p0 pm pN q c J θ := by
  calc (0 : ℝ) < p0 * ∑ θ, q θ := by rw [hq.2, mul_one]; exact hp0
    _ ≤ ∑ θ, numB p0 pm pN q c J θ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ _ => ?_
        unfold numB
        nlinarith [mul_nonneg (hq.1 θ) (mul_nonneg hpm (hc θ).1), mul_nonneg hpN (hJ θ)]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Filter Topology
namespace SelectiveDisclosure
namespace Berge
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A]
theorem recvPayoff_smul (k : ℝ) (π : Θ → ℝ) (a : A) :
    E.recvPayoff (fun θ => π θ / k) a = E.recvPayoff π a / k := by
  unfold Environment.recvPayoff
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => by ring
theorem Astar_div {k : ℝ} (hk : 0 < k) (π : Θ → ℝ) :
    E.Astar (fun θ => π θ / k) = E.Astar π := by
  ext a
  simp only [Environment.Astar, Set.mem_setOf_eq, recvPayoff_smul]
  exact forall_congr' fun a' => div_le_div_iff_of_pos_right hk
abbrev FPpar (Θ : Type u) (A : Type v) := (A → ℝ) × (Θ → ℝ) × (Θ → Option A → ℝ)
def FPgraph (p0 pm pN : ℝ) : Set ((Θ → ℝ) × FPpar Θ A) :=
  {z | z.1 ∈ stdSimplex ℝ Θ ∧ FPbasic E z.2.1 z.2.2.1 ∧ z.2.2.2 ∈ LP.jointSet E z.1 ∧
    (∀ a, z.2.1 a ≠ 0 → a ∈ E.Astar (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2)) ∧
    LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1 ≤ LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2}
noncomputable def Phi0 (p0 pm pN : ℝ) (z : (Θ → ℝ) × FPpar Θ A) : ℝ :=
  p0 * (∑ a, z.2.1 a * E.us a) +
    pm * ∑ θ, z.1 θ * max (E.uState θ) (∑ a, z.2.1 a * E.us a) +
    pN * LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2
noncomputable def W0 (p0 pm pN : ℝ) (b : Θ → ℝ) : ℝ :=
  sSup ((fun q => Phi0 E p0 pm pN (b, q)) '' {q | (b, q) ∈ FPgraph E p0 pm pN})
theorem continuous_v : Continuous fun z : (Θ → ℝ) × FPpar Θ A => ∑ a, z.2.1 a * E.us a := by
  fun_prop
theorem continuous_numBc (p0 pm pN : ℝ) (θ : Θ) :
    Continuous fun z : (Θ → ℝ) × FPpar Θ A => numBc p0 pm pN z.1 z.2.2.1 z.2.2.2 θ := by
  unfold numBc
  have h1 : Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.1 θ := by fun_prop
  have h2 : Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.2 θ none := by fun_prop
  have h3 : Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.1 θ := by fun_prop
  exact (h3.mul (continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_const.min h1))))).add (continuous_const.mul
      (continuous_const.max h2))
theorem continuous_Phi0 (p0 pm pN : ℝ) : Continuous (Phi0 E p0 pm pN : (Θ → ℝ) × FPpar Θ A → ℝ) := by
  have hv := continuous_v E (Θ := Θ)
  unfold Phi0
  refine ((continuous_const.mul hv).add (continuous_const.mul (continuous_finsetSum _ fun θ _ =>
    (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.1 θ by fun_prop).mul
      (continuous_const.max hv)))).add (continuous_const.mul ?_)
  unfold LP.lpObj
  refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
  refine (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.2 θ o by fun_prop).mul ?_
  cases o with
  | none => exact hv
  | some a => exact continuous_const
theorem isClosed_FPgraph (p0 pm pN : ℝ) : IsClosed (FPgraph E p0 pm pN : Set ((Θ → ℝ) × FPpar Θ A)) := by
  have hv := continuous_v E (Θ := Θ)
  set s : Set ((Θ → ℝ) × FPpar Θ A) := {z | z.1 ∈ stdSimplex ℝ Θ} with hs
  have hsc : IsClosed s := by
    have : s = {z | (∀ θ, 0 ≤ z.1 θ) ∧ ∑ θ, z.1 θ = 1} := rfl
    rw [this, Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun θ => isClosed_le continuous_const
      (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.1 θ by fun_prop)).inter
      (isClosed_eq (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => ∑ θ, z.1 θ by fun_prop)
        continuous_const)
  have hB : IsClosed {z : (Θ → ℝ) × FPpar Θ A | FPbasic E z.2.1 z.2.2.1} := by
    have e : {z : (Θ → ℝ) × FPpar Θ A | FPbasic E z.2.1 z.2.2.1} =
        {z | ∀ a, 0 ≤ z.2.1 a} ∩ ({z | ∑ a, z.2.1 a = 1} ∩ ({z | ∀ θ, 0 ≤ z.2.2.1 θ} ∩
          ({z | ∀ θ, z.2.2.1 θ ≤ 1} ∩ ({z | ∀ θ, (∑ a, z.2.1 a * E.us a ≤ E.uState θ) ∨
            z.2.2.1 θ = 1} ∩ {z | ∀ θ, (E.uState θ ≤ ∑ a, z.2.1 a * E.us a) ∨ z.2.2.1 θ = 0})))) := by
      ext z
      simp only [FPbasic, Set.mem_setOf_eq, Set.mem_inter_iff, imp_iff_not_or, not_lt, forall_and,
        and_assoc]
    rw [e]
    have hc : ∀ θ, Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.1 θ := fun θ => by fun_prop
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const
        (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.1 a by fun_prop)
    · exact isClosed_eq (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => ∑ a, z.2.1 a by fun_prop)
        continuous_const
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_le continuous_const (hc θ)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_le (hc θ) continuous_const
    · simp only [Set.setOf_forall, Set.setOf_or]
      exact isClosed_iInter fun θ => (isClosed_le hv continuous_const).union
        (isClosed_eq (hc θ) continuous_const)
    · simp only [Set.setOf_forall, Set.setOf_or]
      exact isClosed_iInter fun θ => (isClosed_le continuous_const hv).union
        (isClosed_eq (hc θ) continuous_const)
  have hJ : IsClosed {z : (Θ → ℝ) × FPpar Θ A | z.2.2.2 ∈ LP.jointSet E z.1} := by
    have e : {z : (Θ → ℝ) × FPpar Θ A | z.2.2.2 ∈ LP.jointSet E z.1} =
        {z | ∀ θ o, 0 ≤ z.2.2.2 θ o} ∩ ({z | ∀ θ, ∑ o, z.2.2.2 θ o = z.1 θ} ∩
          {z | ∀ a a', 0 ≤ ∑ θ, z.2.2.2 θ (some a) * (E.ur θ a - E.ur θ a')}) := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, LP.jointSet, LP.Obedient]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_iInter fun o => isClosed_le continuous_const
        (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.2 θ o by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun θ => isClosed_eq
        (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => ∑ o, z.2.2.2 θ o by fun_prop)
        (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.1 θ by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
        (show Continuous fun z : (Θ → ℝ) × FPpar Θ A =>
          ∑ θ, z.2.2.2 θ (some a) * (E.ur θ a - E.ur θ a') by fun_prop)
  have hA : IsClosed {z : (Θ → ℝ) × FPpar Θ A |
      ∀ a, z.2.1 a ≠ 0 → a ∈ E.Astar (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2)} := by
    have e : {z : (Θ → ℝ) × FPpar Θ A |
        ∀ a, z.2.1 a ≠ 0 → a ∈ E.Astar (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2)} =
        ⋂ a, ({z | z.2.1 a = 0} ∪ ⋂ a', {z | E.recvPayoff (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2) a' ≤
          E.recvPayoff (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2) a}) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Environment.Astar,
        imp_iff_not_or, not_not]
    rw [e]
    have hr : ∀ a, Continuous fun z : (Θ → ℝ) × FPpar Θ A =>
        E.recvPayoff (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2) a := fun a => by
      unfold Environment.recvPayoff
      exact continuous_finsetSum _ fun θ _ => (continuous_numBc p0 pm pN θ).mul continuous_const
    exact isClosed_iInter fun a => (isClosed_eq
      (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.1 a by fun_prop) continuous_const).union
      (isClosed_iInter fun a' => isClosed_le (hr a') (hr a))
  have hO : IsClosed (s ∩ {z : (Θ → ℝ) × FPpar Θ A |
      LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1 ≤ LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2}) := by
    have hcont : ContinuousOn (fun z : (Θ → ℝ) × FPpar Θ A =>
        LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2 - LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1) s := by
      refine ContinuousOn.sub ?_ ?_
      · refine Continuous.continuousOn ?_
        unfold LP.lpObj
        refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun o _ => ?_
        refine (show Continuous fun z : (Θ → ℝ) × FPpar Θ A => z.2.2.2 θ o by fun_prop).mul ?_
        cases o with
        | none => exact hv
        | some a => exact continuous_const
      · have hc2 : ContinuousOn ((fun q : ℝ × (Θ → ℝ) => LP.lpVal E q.1 q.2) ∘
            (fun z : (Θ → ℝ) × FPpar Θ A => ((∑ a, z.2.1 a * E.us a : ℝ), z.1))) s :=
          (LP.lpVal_continuousOn E).comp (hv.prodMk continuous_fst).continuousOn
            (fun z hz => ⟨Set.mem_univ _, hz⟩)
        exact hc2
    have := hcont.preimage_isClosed_of_isClosed hsc (isClosed_Ici (a := (0 : ℝ)))
    have e2 : (s ∩ {z : (Θ → ℝ) × FPpar Θ A |
        LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1 ≤ LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2}) =
        s ∩ (fun z : (Θ → ℝ) × FPpar Θ A =>
          LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2 - LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1) ⁻¹'
            Set.Ici 0 := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
    rw [e2]; exact this
  have e : FPgraph E p0 pm pN = (s ∩ {z : (Θ → ℝ) × FPpar Θ A |
      LP.lpVal E (∑ a, z.2.1 a * E.us a) z.1 ≤ LP.lpObj E (∑ a, z.2.1 a * E.us a) z.2.2.2}) ∩
      ({z | FPbasic E z.2.1 z.2.2.1} ∩ ({z | z.2.2.2 ∈ LP.jointSet E z.1} ∩
        {z | ∀ a, z.2.1 a ≠ 0 → a ∈ E.Astar (numBc p0 pm pN z.1 z.2.2.1 z.2.2.2)})) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h5⟩, h2, h3, h4⟩
    · rintro ⟨⟨h1, h5⟩, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4, h5⟩
  rw [e]
  exact hO.inter (hB.inter (hJ.inter hA))
def FPbox : Set (FPpar Θ A) :=
  (Set.pi Set.univ fun _ => Set.Icc 0 1) ×ˢ ((Set.pi Set.univ fun _ => Set.Icc 0 1) ×ˢ
    (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1))
theorem isCompact_FPbox : IsCompact (FPbox : Set (FPpar Θ A)) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc))
theorem FPgraph_box (p0 pm pN : ℝ) : ∀ z ∈ FPgraph E p0 pm pN, z.2 ∈ (FPbox : Set (FPpar Θ A)) := by
  rintro z ⟨hb, ⟨h0, h1, hc, -, -⟩, hJ, -, -⟩
  refine ⟨fun a _ => ⟨h0 a, ?_⟩, fun θ _ => hc θ, fun θ _ o _ => ⟨hJ.1 θ o, ?_⟩⟩
  · rw [← h1]; exact Finset.single_le_sum (fun a' _ => h0 a') (Finset.mem_univ a)
  · exact (LP.jointSet_bound E hJ θ o).trans
      ((Finset.single_le_sum (fun θ' _ => hb.1 θ') (Finset.mem_univ θ)).trans_eq hb.2)
theorem fpData_mem {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) {q : FPpar Θ A} (hB : FPbasic E q.1 q.2.1)
    (hF : FPprop E p0 pm pN b q.1 q.2.1 q.2.2) : (b, q) ∈ FPgraph E p0 pm pN := by
  obtain ⟨hJ, hA, hopt⟩ := hF
  refine ⟨hb, hB, hJ, fun a ha => ?_, ?_⟩
  · have h := hA a ha
    have hpos : 0 < ∑ θ, numBc p0 pm pN b q.2.1 q.2.2 θ := by
      rw [numBc_eq hB.2.2.1 (fun θ => hJ.1 θ none)]
      exact numB_sum_pos' hp0 hpm hpN hb hB.2.2.1 (fun θ => hJ.1 θ none)
    unfold betaB at h
    rwa [Astar_div E hpos] at h
  · rw [lpObj_opt_eq' E hJ hopt]
theorem W0_usc {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) :
    UpperSemicontinuousOn (W0 E p0 pm pN) (stdSimplex ℝ Θ) := by
  have h := Berge.usc_sSup_of_isClosed (isClosed_FPgraph E p0 pm pN) isCompact_FPbox
    (FPgraph_box E p0 pm pN) (continuous_Phi0 E p0 pm pN) (S := stdSimplex ℝ Θ)
    (fun b hb => by
      obtain ⟨q, hB, hF⟩ := fpD_exists E hp0 hpm hpN hb
      exact ⟨q, fpData_mem E hp0 hpm hpN hb hB hF⟩)
  exact h
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem sum_headVal_bdd (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    Bdd fun σ0 => ∑' s, probOut E.π0 σ0 s * headVal E p σs α σ0 s := by
  have hπ := prior_simplex' E
  have hB := abs_headVal_le E p σs α
  exact ⟨usBound E, fun σ0 => by
      have hs1 : Summable fun s => probOut E.π0 σ0 s * usBound E :=
        (summable_probOut E.π0 σ0).mul_right _
      have hs2 : Summable fun s => ‖probOut E.π0 σ0 s * headVal E p σs α σ0 s‖ :=
        Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hπ σ0 s)]
          exact mul_le_mul_of_nonneg_left (hB σ0 s) (probOut_nonneg hπ σ0 s)) hs1
      calc |∑' s, probOut E.π0 σ0 s * headVal E p σs α σ0 s|
          ≤ ∑' s, ‖probOut E.π0 σ0 s * headVal E p σs α σ0 s‖ := norm_tsum_le_tsum_norm hs2
        _ ≤ ∑' s, probOut E.π0 σ0 s * usBound E := Summable.tsum_le_tsum (fun s => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probOut_nonneg hπ σ0 s)]
            exact mul_le_mul_of_nonneg_left (hB σ0 s) (probOut_nonneg hπ σ0 s)) hs2 hs1
        _ = usBound E := by rw [tsum_mul_right, tsum_probOut hπ, one_mul]⟩
theorem exante_D' (S : SeqHyp d E p) {W : (Θ → ℝ) → ℝ}
    (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ} (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C)
    (hoff : ∀ σ0 s, σ0 ≠ d.σ0 → probOut E.π0 σ0 s ≠ 0 →
      headVal E p (GD E d) (αD E p d) σ0 s ≤ W (postOf E.π0 σ0 s))
    (hon : Cv W E.π0 ≤ ∑' s, probOut E.π0 d.σ0 s * headVal E p (GD E d) (αD E p d) d.σ0 s)
    (σs' : SenderStrategy Θ) :
    senderPayoff E p σs' (αD E p d) ≤ senderPayoff E p (GD E d) (αD E p d) := by
  have hπ := prior_simplex' E
  set M := ∑' s, probOut E.π0 d.σ0 s * headVal E p (GD E d) (αD E p d) d.σ0 s
  rw [payoff_pure E p (GD E d) (αD E p d) rfl, payoff_decomp]
  have hB := abs_headVal_le E p σs' (αD E p d)
  have hBG := abs_headVal_le E p (GD E d) (αD E p d)
  have hY : ∀ σ0, ∑' s, probOut E.π0 σ0 s * headVal E p σs' (αD E p d) σ0 s ≤ M := by
    intro σ0
    by_cases hσ : σ0 = d.σ0
    · subst hσ
      refine Summable.tsum_le_tsum (fun s => ?_)
        (summable_probOut_mul' hπ d.σ0 fun s _ => hB d.σ0 s)
        (summable_probOut_mul' hπ d.σ0 fun s _ => hBG d.σ0 s)
      by_cases h : probOut E.π0 d.σ0 s = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (headVal_le d E p S σs' h) (probOut_nonneg hπ d.σ0 s)
    · refine le_trans (le_trans ?_ (Cv_jensen hW hC hπ σ0)) hon
      refine Summable.tsum_le_tsum (fun s => ?_)
        (summable_probOut_mul' hπ σ0 fun s _ => hB σ0 s)
        (summable_probOut_mul' hπ σ0 fun s hs => hC _ (postOf_simplex hπ hs))
      by_cases h : probOut E.π0 σ0 s = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left ((headVal_le d E p S σs' h).trans (hoff σ0 s hσ h))
          (probOut_nonneg hπ σ0 s)
  have := expect_mono σs'.init (sum_headVal_bdd E p σs' (αD E p d))
    (⟨|M|, fun _ => le_rfl⟩ : Bdd (fun _ : Experiment Θ => M)) (fun σ0 _ => hY σ0)
  rwa [expect_const] at this
theorem pebeD' (S : SeqHyp d E p) {W : (Θ → ℝ) → ℝ}
    (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ} (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C)
    (hoff : ∀ σ0 s, σ0 ≠ d.σ0 → probOut E.π0 σ0 s ≠ 0 →
      headVal E p (GD E d) (αD E p d) σ0 s ≤ W (postOf E.π0 σ0 s))
    (hon : Cv W E.π0 ≤ ∑' s, probOut E.π0 d.σ0 s * headVal E p (GD E d) (αD E p d) d.σ0 s) :
    IsPEBE E p (GD E d) (αD E p d) (νD E p d) :=
  ⟨νD_cps E p d, νD_induced E p d, fun h hne a ha => αD_opt E p d S.hlx h hne a ha,
    exante_D' d E p S hW hC hoff hon,
    fun t h hne hSI σs' => exp_condD d E p S.H S.I S.Hd S.hvrev S.hvLH S.Hw t h hne hSI σs',
    fun t hs hS σs' => disc_condD d E p S.H S.I S.Hd t hs hS σs'⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem pmf_summable_toReal' (q : PMF ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Summable fun t => (if P t then 0 else q t).toReal :=
  Summable.of_nonneg_of_le (fun t => ENNReal.toReal_nonneg)
    (fun t => by split_ifs <;> simp) (pmf_summable_toReal q)
theorem tsum_ite_toReal (q : PMF ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑' t, (if P t then 0 else q t).toReal = (∑' t, if P t then 0 else q t).toReal := by
  rw [ENNReal.tsum_toReal_eq]
  intro t; split_ifs <;> simp [PMF.apply_ne_top]
theorem tsum_three (q : PMF ℕ) (T : ℕ → Prop) [DecidablePred T] (V0 V1 V2 : ℝ) :
    ∑' t, (q t).toReal * (if t = 0 then V0 else if T t then V2 else V1) =
      (q 0).toReal * V0 + (∑' t, if t = 0 ∨ T t then 0 else q t).toReal * V1 +
        (∑' t, if t = 0 ∨ ¬ T t then 0 else q t).toReal * V2 := by
  classical
  have hpt : ∀ t, (q t).toReal * (if t = 0 then V0 else if T t then V2 else V1) =
      (if t ≠ 0 then 0 else q t).toReal * V0 + (if t = 0 ∨ T t then 0 else q t).toReal * V1 +
        (if t = 0 ∨ ¬ T t then 0 else q t).toReal * V2 := by
    intro t
    by_cases h0 : t = 0
    · subst h0; simp
    · by_cases hT : T t <;> simp [h0, hT]
  simp_rw [hpt]
  rw [Summable.tsum_add (((pmf_summable_toReal' q _).mul_right _).add
      ((pmf_summable_toReal' q _).mul_right _)) ((pmf_summable_toReal' q _).mul_right _),
    Summable.tsum_add ((pmf_summable_toReal' q _).mul_right _) ((pmf_summable_toReal' q _).mul_right _),
    tsum_mul_right, tsum_mul_right, tsum_mul_right, tsum_ite_toReal, tsum_ite_toReal,
    tsum_ite_toReal]
  congr 3
  rw [tsum_eq_single 0]
  · simp
  · intro t ht; simp [ht]
theorem Gg_m0 {m : ℕ} (hm : m = 0) (vH : ℝ) (FA FC : (Θ → ℝ) → ℝ) (t : ℕ) (h : Hist Θ)
    (μ : Θ → ℝ) : Gg m vH FA FC t h μ = FC μ := by
  unfold Gg; rw [if_neg (by omega), if_neg (by omega)]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable {E : Environment Θ A} [Nonempty A] {p : PMF ℕ}
noncomputable def qOf (r : HeadData Θ A) : FPpar Θ A := (fun a => (r.l a).toReal, r.cL, r.J0)
theorem val_qOf (r : HeadData Θ A) : ∑ a, (qOf r).1 a * E.us a = lval E r.l := rfl
theorem sum_toReal_pmf (l : PMF A) : ∑ a, (l a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _)]
  have : ∑ a, l a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional A)]; exact PMF.tsum_coe l
  rw [this, ENNReal.toReal_one]
theorem Astar_numBc_rev {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    {x : Experiment Θ × ℕ} {θ : Θ} (hθ : St [x] = {θ}) {c : Θ → ℝ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E (naiveBelief E [x])) :
    E.Astar (numBc p0 pm pN (naiveBelief E [x]) c J) = E.Astar (Pi.single θ 1) := by
  have hb : naiveBelief E [x] = Pi.single θ 1 := by
    have hS : (St [x]).Nonempty := ⟨θ, by rw [hθ]; exact Finset.mem_singleton_self θ⟩
    have hsx := naiveBelief_simplex' E hS
    have hz : ∀ θ', θ' ≠ θ → naiveBelief E [x] θ' = 0 := fun θ' hne => by
      by_contra h
      have := mem_St_of_naiveBelief E h
      rw [hθ, Finset.mem_singleton] at this; exact hne this
    funext θ'
    by_cases h : θ' = θ
    · subst h
      have h1 := hsx.2
      rw [Finset.sum_eq_single θ' (fun θ'' _ hne => hz θ'' hne) (by simp)] at h1
      simp [h1]
    · rw [hz θ' h]; simp [h]
  set k := numBc p0 pm pN (naiveBelief E [x]) c J θ
  have hk : 0 < k := by
    show 0 < naiveBelief E [x] θ * (p0 + pm * max 0 (min 1 (c θ))) + pN * max 0 (J θ none)
    rw [hb, Pi.single_eq_same, one_mul]
    have := le_max_left 0 (min 1 (c θ))
    have := le_max_left 0 (J θ none)
    nlinarith [mul_nonneg hpm (le_max_left 0 (min 1 (c θ))), mul_nonneg hpN (le_max_left 0 (J θ none))]
  have he : (fun θ' => numBc p0 pm pN (naiveBelief E [x]) c J θ' / k) = Pi.single θ 1 := by
    funext θ'
    by_cases h : θ' = θ
    · subst h; simp [k, div_self hk.ne']
    · have hJ0 : J θ' none = 0 :=
        le_antisymm ((LP.jointSet_bound E hJ θ' none).trans_eq (by rw [hb]; simp [h])) (hJ.1 θ' none)
      simp only [numBc, hb, Pi.single_apply, if_neg h, hJ0, max_self]; simp
  rw [← he, Astar_div E hk]
variable (E p)
theorem rec_mem_graph (hp0 : p 0 ≠ 0) {x : Experiment Θ × ℕ} {r : HeadData Θ A}
    (hR : RecOK E p (NtopOf p) x r) (hS : (St [x]).Nonempty) :
    (naiveBelief E [x], qOf r) ∈ FPgraph E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p)) := by
  have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
  have hb := naiveBelief_simplex' E hS
  obtain ⟨hJ, hopt⟩ := hR.hJ hS
  refine ⟨hb, ⟨fun a => ENNReal.toReal_nonneg, sum_toReal_pmf r.l, hR.hc, hR.hfp1, hR.hfp0⟩, hJ,
    fun a ha => ?_, ?_⟩
  · by_cases hr : Revealed [x]
    · obtain ⟨θ, hθ⟩ := hr
      show a ∈ E.Astar (numBc _ _ _ _ r.cL r.J0)
      rw [Astar_numBc_rev hp0' (RmE_nonneg p _) (RtE_nonneg p _) hθ hJ]
      have hl := (hR.hrev θ hθ).2
      have ha' : r.l a ≠ 0 := fun h => ha (by simp [qOf, h])
      rw [hl, PMF.pure_apply] at ha'
      split_ifs at ha' with hab
      · rw [hab]; exact bestU_mem E _
      · exact absurd rfl ha'
    · obtain ⟨-, hA⟩ := hR.hfix hp0 hr hS
      have ha' : r.l a ≠ 0 := fun h => ha (by simp [qOf, h])
      have h := hA a ha'
      have hpos : 0 < ∑ θ, numBc (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))
          (naiveBelief E [x]) r.cL r.J0 θ := by
        rw [numBc_eq hR.hc (fun θ => hJ.1 θ none)]
        exact numB_sum_pos' hp0' (RmE_nonneg p _) (RtE_nonneg p _) hb hR.hc (fun θ => hJ.1 θ none)
      unfold betaB at h
      rw [Astar_div E hpos] at h
      exact h
  · show LP.lpVal E (lval E r.l) _ ≤ LP.lpObj E (lval E r.l) r.J0
    rw [hopt]
theorem bddAbove_W0 (p0 pm pN : ℝ) (b : Θ → ℝ) :
    BddAbove ((fun q => Phi0 E p0 pm pN (b, q)) '' {q | (b, q) ∈ FPgraph E p0 pm pN}) := by
  have hK : IsCompact {q : FPpar Θ A | (b, q) ∈ FPgraph E p0 pm pN} :=
    isCompact_FPbox.of_isClosed_subset
      ((isClosed_FPgraph E p0 pm pN).preimage (continuous_const.prodMk continuous_id))
      (fun q hq => FPgraph_box E p0 pm pN _ hq)
  exact (hK.image ((continuous_Phi0 E p0 pm pN).comp
    (continuous_const.prodMk continuous_id))).bddAbove
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem fiber_compact (p0 pm pN : ℝ) (b : Θ → ℝ) :
    IsCompact {q : FPpar Θ A | (b, q) ∈ FPgraph E p0 pm pN} :=
  isCompact_FPbox.of_isClosed_subset
    ((isClosed_FPgraph E p0 pm pN).preimage (continuous_const.prodMk continuous_id))
    (fun q hq => FPgraph_box E p0 pm pN _ hq)
theorem W0_attained {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) :
    ∃ q, (b, q) ∈ FPgraph E p0 pm pN ∧ Phi0 E p0 pm pN (b, q) = W0 E p0 pm pN b := by
  obtain ⟨q0, hB, hF⟩ := fpD_exists E hp0 hpm hpN hb
  have hne : {q : FPpar Θ A | (b, q) ∈ FPgraph E p0 pm pN}.Nonempty :=
    ⟨q0, fpData_mem E hp0 hpm hpN hb hB hF⟩
  obtain ⟨q, hq, hmax⟩ := (fiber_compact E p0 pm pN b).exists_isMaxOn hne
    ((continuous_Phi0 E p0 pm pN).comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨q, hq, ?_⟩
  unfold W0
  refine (IsGreatest.csSup_eq (s := (fun q => Phi0 E p0 pm pN (b, q)) ''
    {q | (b, q) ∈ FPgraph E p0 pm pN}) ⟨⟨q, hq, rfl⟩, ?_⟩).symm
  rintro _ ⟨q', hq', rfl⟩
  exact hmax hq'
theorem W0_le_of {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) {M : ℝ}
    (hM : ∀ q, (b, q) ∈ FPgraph E p0 pm pN → Phi0 E p0 pm pN (b, q) ≤ M) :
    W0 E p0 pm pN b ≤ M := by
  obtain ⟨q, hq, he⟩ := W0_attained E hp0 hpm hpN hb
  rw [← he]; exact hM q hq
theorem Astar_numBc_single {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    {θ : Θ} {c : Θ → ℝ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E (Pi.single θ 1)) :
    E.Astar (numBc p0 pm pN (Pi.single θ 1) c J) = E.Astar (Pi.single θ 1) := by
  set k := numBc p0 pm pN (Pi.single θ 1) c J θ
  have hk : 0 < k := by
    show 0 < (Pi.single θ 1 : Θ → ℝ) θ * (p0 + pm * max 0 (min 1 (c θ))) + pN * max 0 (J θ none)
    rw [Pi.single_eq_same, one_mul]
    nlinarith [mul_nonneg hpm (le_max_left 0 (min 1 (c θ))), mul_nonneg hpN (le_max_left 0 (J θ none))]
  have he : (fun θ' => numBc p0 pm pN (Pi.single θ 1) c J θ' / k) = Pi.single θ 1 := by
    funext θ'
    by_cases h : θ' = θ
    · subst h; simp [k, div_self hk.ne']
    · have hJ0 : J θ' none = 0 :=
        le_antisymm ((LP.jointSet_bound E hJ θ' none).trans_eq (by simp [h])) (hJ.1 θ' none)
      simp only [numBc, Pi.single_apply, if_neg h, hJ0, max_self]; simp
  rw [show E.Astar (Pi.single θ 1) = E.Astar (fun θ' => numBc p0 pm pN (Pi.single θ 1) c J θ' / k)
    by rw [he]]
  exact (Astar_div E hk _).symm
theorem mem_Astar_single_of_obedient {θ : Θ} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E (Pi.single θ 1)) {a : A} (ha : J θ (some a) ≠ 0) :
    a ∈ E.Astar (Pi.single θ 1) := by
  intro a'
  have hz : ∀ θ', θ' ≠ θ → J θ' (some a) = 0 := fun θ' h =>
    le_antisymm ((LP.jointSet_bound E hJ θ' (some a)).trans_eq (by simp [h])) (hJ.1 θ' _)
  have hob := hJ.2.2 a a'
  rw [Finset.sum_eq_single θ (fun θ' _ h => by rw [hz θ' h, zero_mul]) (by simp)] at hob
  have hpos : 0 < J θ (some a) := lt_of_le_of_ne (hJ.1 θ _) (Ne.symm ha)
  have : 0 ≤ E.ur θ a - E.ur θ a' := nonneg_of_mul_nonneg_right (by linarith [hob]) hpos
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp),
    Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp)]
  simp; linarith
theorem mass_sum (Ntop : Option ℕ) : (p 0).toReal + RmE p Ntop + RtE p Ntop = 1 := by
  classical
  have h := tsum_three p (fun t => Ntop = some t) 1 1 1
  simp only [ite_self, mul_one] at h
  have e1 : RmE p Ntop = (∑' t, if t = 0 ∨ Ntop = some t then 0 else p t).toReal := by
    unfold RmE; congr 1
  have e2 : RtE p Ntop = (∑' t, if t = 0 ∨ ¬ Ntop = some t then 0 else p t).toReal := by
    unfold RtE; congr 1
  rw [e1, e2, ← h, ← ENNReal.tsum_toReal_eq (fun t => PMF.apply_ne_top _ _), PMF.tsum_coe,
    ENNReal.toReal_one]
theorem Phi0_single_le {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    (hsum : p0 + pm + pN = 1) {θ : Θ} {q : FPpar Θ A}
    (hq : (Pi.single θ 1, q) ∈ FPgraph E p0 pm pN) :
    Phi0 E p0 pm pN (Pi.single θ 1, q) ≤ E.uState θ := by
  classical
  obtain ⟨-, ⟨h0, h1, -, -, -⟩, hJ, hA, -⟩ := hq
  set v := ∑ a, q.1 a * E.us a
  have hv : v ≤ E.uState θ := by
    calc v ≤ ∑ a, q.1 a * E.uState θ := Finset.sum_le_sum fun a _ => by
            by_cases ha : q.1 a = 0
            · rw [ha, zero_mul, zero_mul]
            · have := hA a ha
              rw [Astar_numBc_single E hp0 hpm hpN hJ] at this
              exact mul_le_mul_of_nonneg_left (us_le_uBar E this) (h0 a)
      _ = E.uState θ := by rw [← Finset.sum_mul, h1, one_mul]
  have hL : LP.lpObj E v q.2.2 ≤ E.uState θ := by
    unfold LP.lpObj
    have hz : ∀ θ', θ' ≠ θ → ∀ o, q.2.2 θ' o = 0 := fun θ' h o =>
      le_antisymm ((LP.jointSet_bound E hJ θ' o).trans_eq (by simp [h])) (hJ.1 θ' o)
    rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [hz θ' h]) (by simp)]
    calc ∑ o, q.2.2 θ o * LP.val E v o ≤ ∑ o, q.2.2 θ o * E.uState θ :=
          Finset.sum_le_sum fun o _ => by
            by_cases ho : q.2.2 θ o = 0
            · rw [ho, zero_mul, zero_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ o)
            cases o with
            | none => exact hv
            | some a => exact us_le_uBar E (mem_Astar_single_of_obedient E hJ ho)
      _ = E.uState θ := by rw [← Finset.sum_mul, hJ.2.1 θ]; simp
  have hs : ∑ θ', (Pi.single θ 1 : Θ → ℝ) θ' * max (E.uState θ') v = E.uState θ := by
    rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp), Pi.single_eq_same, one_mul,
      max_eq_left hv]
  show p0 * v + pm * ∑ θ', (Pi.single θ 1 : Θ → ℝ) θ' * max (E.uState θ') v +
    pN * LP.lpObj E v q.2.2 ≤ E.uState θ
  rw [hs]
  have e : E.uState θ = p0 * E.uState θ + pm * E.uState θ + pN * E.uState θ := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  linarith [mul_le_mul_of_nonneg_left hv hp0.le, mul_le_mul_of_nonneg_left hL hpN]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace SelectiveDisclosure
namespace Dsn
open Infra CavW
variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
section Split
variable {K : ℕ} {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {w : Fin K → ℝ} {b : Fin K → Θ → ℝ}
  (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, b i ∈ stdSimplex ℝ Θ) (hs : ∀ θ, ∑ i, w i * b i θ = μ θ)
include hw hb in
theorem wb_nonneg (i : Fin K) (θ : Θ) : 0 ≤ w i * b i θ := mul_nonneg (hw i) ((hb i).1 θ)
include hw hb hs in
theorem wb_zero {θ : Θ} (h : μ θ = 0) (i : Fin K) : w i * b i θ = 0 := by
  have := hs θ
  rw [h] at this
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => wb_nonneg hw hb i θ)).1 this i
    (Finset.mem_univ i)
include hw hb hs in
theorem splitW_sum (θ : Θ) (hθ : 0 < μ θ) :
    ∑ i, ENNReal.ofReal (w i * b i θ / μ θ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (wb_nonneg hw hb i θ) hθ.le),
    ← Finset.sum_div, hs θ, div_self hθ.ne', ENNReal.ofReal_one]
open Classical in
noncomputable def splitX : Experiment Θ := fun θ =>
  if hθ : 0 < μ θ then
    (PMF.ofFintype (fun i => ENNReal.ofReal (w i * b i θ / μ θ)) (splitW_sum hw hb hs θ hθ)).map
      (fun i : Fin K => (i : ℕ))
  else PMF.pure 0
theorem fin_val_inj : Function.Injective (fun i : Fin K => (i : ℕ)) := fun i j h => Fin.ext h
include hμ in
theorem splitX_mul (θ : Θ) (i : Fin K) :
    μ θ * (splitX hw hb hs θ (i : ℕ)).toReal = w i * b i θ := by
  unfold splitX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, map_inj_apply fin_val_inj, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (wb_nonneg hw hb i θ) hθ.le)]
    field_simp
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul, wb_zero hw hb hs h0 i]
include hμ in
theorem splitX_mul_out (θ : Θ) (s : ℕ) (hs' : K ≤ s) :
    μ θ * (splitX hw hb hs θ s).toReal = 0 := by
  unfold splitX
  by_cases hθ : 0 < μ θ
  · rw [dif_pos hθ, PMF.map_apply, ENNReal.tsum_eq_zero.2 (fun i => by
      rw [if_neg]; intro h; have := i.2; omega)]
    simp only [ENNReal.toReal_zero, mul_zero]
  · have h0 : μ θ = 0 := le_antisymm (not_lt.1 hθ) (hμ.1 θ)
    rw [dif_neg hθ, h0, zero_mul]
include hμ in
theorem probOut_splitX (i : Fin K) : probOut μ (splitX hw hb hs) (i : ℕ) = w i := by
  unfold probOut
  simp_rw [splitX_mul hμ hw hb hs]
  rw [← Finset.mul_sum, (hb i).2, mul_one]
include hμ in
theorem probOut_splitX_out (s : ℕ) (hs' : K ≤ s) : probOut μ (splitX hw hb hs) s = 0 :=
  Finset.sum_eq_zero fun θ _ => splitX_mul_out hμ hw hb hs θ s hs'
include hμ in
theorem postOf_splitX (i : Fin K) (hi : w i ≠ 0) :
    postOf μ (splitX hw hb hs) (i : ℕ) = b i := by
  funext θ
  unfold postOf
  change μ θ * _ / probOut μ (splitX hw hb hs) (i : ℕ) = _
  rw [splitX_mul hμ hw hb hs, probOut_splitX hμ hw hb hs]
  field_simp
include hμ in
theorem sum_splitX_ge (V : ℕ → ℝ) (W : (Θ → ℝ) → ℝ)
    (hV : ∀ i : Fin K, w i ≠ 0 → W (b i) ≤ V i) :
    ∑ i, w i * W (b i) ≤ ∑' s, probOut μ (splitX hw hb hs) s * V s := by
  have hsupp : Function.support (fun s => probOut μ (splitX hw hb hs) s * V s) ⊆
      Set.range (fun i : Fin K => (i : ℕ)) := by
    intro s hs'
    by_contra hc
    apply hs'
    have hK : K ≤ s := by
      by_contra h; exact hc ⟨⟨s, by omega⟩, rfl⟩
    simp only [probOut_splitX_out hμ hw hb hs s hK, zero_mul]
  rw [← fin_val_inj.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [probOut_splitX hμ hw hb hs]
  by_cases hi : w i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (hV i hi) (hw i)
end Split
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
noncomputable def recQ (q : FPpar Θ A) (x : Experiment Θ × ℕ) : HeadData Θ A :=
  { m := 0, l := toPMF q.1, vH := ∑ a, q.1 a * E.us a, cL := q.2.1, wI := 0, th0 := thG E [x],
    J0 := q.2.2 }
theorem qOf_recQ {q : FPpar Θ A} (h0 : ∀ a, 0 ≤ q.1 a) (h1 : ∑ a, q.1 a = 1)
    (x : Experiment Θ × ℕ) : qOf (recQ E q x) = q := by
  obtain ⟨l, c, J⟩ := q
  simp only [qOf, recQ]
  congr 1
  funext a; exact toPMF_toReal h0 h1 a
theorem recQ_ok (hp0 : p 0 ≠ 0) {q : FPpar Θ A} {x : Experiment Θ × ℕ} (hr : ¬ Revealed [x])
    (hq : (naiveBelief E [x], q) ∈ FPgraph E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))) :
    RecOK E p (NtopOf p) x (recQ E q x) := by
  obtain ⟨hb, ⟨h0, h1, hc, hf1, hf0⟩, hJ, hA, hopt⟩ := hq
  have hlv : lval E (toPMF q.1) = ∑ a, q.1 a * E.us a := lval_toPMF E h0 h1
  have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
  refine ⟨rfl, hc, fun θ h => hf1 θ (hlv ▸ h), fun θ h => hf0 θ (hlv ▸ h), hlv.symm, rfl,
    fun θ h => absurd ⟨θ, h⟩ hr, fun hS => ⟨hJ, ?_⟩, fun _ _ hS => ⟨hJ, fun a ha => ?_⟩⟩
  · show LP.lpObj E (lval E (toPMF q.1)) q.2.2 = LP.lpVal E (lval E (toPMF q.1)) (naiveBelief E [x])
    rw [hlv]; exact le_antisymm (LP.le_lpVal E hJ) hopt
  · have ha' : q.1 a ≠ 0 := toPMF_ne h0 h1 ha
    have h := hA a ha'
    have hpos : 0 < ∑ θ, numBc (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))
        (naiveBelief E [x]) q.2.1 q.2.2 θ := by
      rw [numBc_eq hc (fun θ => hJ.1 θ none)]
      exact numB_sum_pos' hp0' (RmE_nonneg p _) (RtE_nonneg p _) hb hc (fun θ => hJ.1 θ none)
    show a ∈ E.Astar (betaB _ _ _ _ q.2.1 q.2.2)
    unfold betaB
    rw [Astar_div E hpos]; exact h
noncomputable def UB : ℝ := ∑ a, |E.us a| + ∑ θ, |E.uState θ|
theorem abs_us_le (a : A) : |E.us a| ≤ UB E := by
  unfold UB
  have := Finset.single_le_sum (fun a' _ => abs_nonneg (E.us a')) (Finset.mem_univ a)
  have := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) => abs_nonneg (E.uState θ)
  linarith
theorem abs_uState_le' (θ : Θ) : |E.uState θ| ≤ UB E := by
  unfold UB
  have := Finset.single_le_sum (fun θ' _ => abs_nonneg (E.uState θ')) (Finset.mem_univ θ)
  have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (E.us a)
  linarith
theorem abs_v_le {l : A → ℝ} (h0 : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1) :
    |∑ a, l a * E.us a| ≤ UB E := by
  calc |∑ a, l a * E.us a| ≤ ∑ a, |l a * E.us a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, l a * UB E := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (h0 a)]
        exact mul_le_mul_of_nonneg_left (abs_us_le E a) (h0 a)
    _ = UB E := by rw [← Finset.sum_mul, h1, one_mul]
theorem abs_Phi0_le {p0 pm pN : ℝ} (hp0 : 0 ≤ p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    (hsum : p0 + pm + pN = 1) {z : (Θ → ℝ) × FPpar Θ A} (hz : z ∈ FPgraph E p0 pm pN) :
    |Phi0 E p0 pm pN z| ≤ UB E := by
  obtain ⟨hb, ⟨h0, h1, -, -, -⟩, hJ, -, -⟩ := hz
  set v := ∑ a, z.2.1 a * E.us a
  have hv : |v| ≤ UB E := abs_v_le E h0 h1
  have hM : |∑ θ, z.1 θ * max (E.uState θ) v| ≤ UB E := by
    calc |∑ θ, z.1 θ * max (E.uState θ) v| ≤ ∑ θ, |z.1 θ * max (E.uState θ) v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ θ, z.1 θ * UB E := Finset.sum_le_sum fun θ _ => by
          rw [abs_mul, abs_of_nonneg (hb.1 θ)]
          refine mul_le_mul_of_nonneg_left ?_ (hb.1 θ)
          rw [abs_le]
          have := abs_le.1 (abs_uState_le' E θ)
          have := abs_le.1 hv
          constructor
          · exact le_trans (by linarith) (le_max_left _ _)
          · exact max_le (by linarith) (by linarith)
      _ = UB E := by rw [← Finset.sum_mul, hb.2, one_mul]
  have hL : |LP.lpObj E v z.2.2.2| ≤ UB E := by
    unfold LP.lpObj
    calc |∑ θ, ∑ o, z.2.2.2 θ o * LP.val E v o| ≤ ∑ θ, ∑ o, |z.2.2.2 θ o * LP.val E v o| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ θ, ∑ o, z.2.2.2 θ o * UB E := Finset.sum_le_sum fun θ _ => Finset.sum_le_sum
          fun o _ => by
            rw [abs_mul, abs_of_nonneg (hJ.1 θ o)]
            refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ o)
            cases o with
            | none => exact hv
            | some a => exact abs_us_le E a
      _ = UB E := by
          simp_rw [← Finset.sum_mul, hJ.2.1]
          first | rw [hb.2, one_mul] | rw [← Finset.sum_mul, hb.2, one_mul]
  unfold Phi0
  calc |p0 * v + pm * ∑ θ, z.1 θ * max (E.uState θ) v + pN * LP.lpObj E v z.2.2.2|
      ≤ p0 * |v| + pm * |∑ θ, z.1 θ * max (E.uState θ) v| + pN * |LP.lpObj E v z.2.2.2| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg hp0]
        · rw [abs_mul, abs_of_nonneg hpm]
        · rw [abs_mul, abs_of_nonneg hpN]
    _ ≤ p0 * UB E + pm * UB E + pN * UB E := by
        gcongr
    _ = UB E := by rw [← add_mul, ← add_mul, hsum, one_mul]
theorem abs_W0_le {p0 pm pN : ℝ} (hp0 : 0 < p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    (hsum : p0 + pm + pN = 1) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    |W0 E p0 pm pN b| ≤ UB E := by
  obtain ⟨q, hq, he⟩ := W0_attained E hp0 hpm hpN hb
  rw [← he]; exact abs_Phi0_le E hp0.le hpm hpN hsum hq
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem naiveBelief_single_of' {h : Hist Θ} {θ : Θ} (hθ : St h = {θ}) :
    naiveBelief E h = Pi.single θ 1 := by
  have hS : (St h).Nonempty := by rw [hθ]; simp
  refine simplex_single ⟨naiveBelief_simplex' E hS, fun θ' h' => ?_⟩
  rw [← hθ]; exact mem_St_of_naiveBelief E h'
noncomputable def W0p : (Θ → ℝ) → ℝ :=
  W0 E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))
open Classical in
noncomputable def qstar (b : Θ → ℝ) : FPpar Θ A :=
  if h : 0 < (p 0).toReal ∧ b ∈ stdSimplex ℝ Θ then
    Classical.choose (W0_attained E h.1 (RmE_nonneg p (NtopOf p)) (RtE_nonneg p (NtopOf p)) h.2)
  else 0
theorem qstar_spec (hp0 : p 0 ≠ 0) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    (b, qstar E p b) ∈ FPgraph E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p)) ∧
      Phi0 E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p)) (b, qstar E p b) = W0p E p b := by
  have h : 0 < (p 0).toReal ∧ b ∈ stdSimplex ℝ Θ :=
    ⟨ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _), hb⟩
  unfold qstar
  rw [dif_pos h]
  exact Classical.choose_spec (W0_attained E h.1 (RmE_nonneg p (NtopOf p))
    (RtE_nonneg p (NtopOf p)) h.2)
theorem Phi0_rec0_rev (hp0 : p 0 ≠ 0) {x : Experiment Θ × ℕ} {θ : Θ} (hθ : St [x] = {θ}) :
    E.uState θ ≤ Phi0 E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))
      (naiveBelief E [x], qOf (rec0 E p (NtopOf p) x)) := by
  have hR := rec0_ok E p (NtopOf p) hp0 x
  have hS : (St [x]).Nonempty := by rw [hθ]; simp
  have hb := naiveBelief_single_of' E hθ
  obtain ⟨hJ, hopt⟩ := hR.hJ hS
  have hv : lval E (rec0 E p (NtopOf p) x).l = E.uState θ := (hR.hrev θ hθ).1
  have hsum := mass_sum p (NtopOf p)
  have hL : E.uState θ ≤ LP.lpObj E (E.uState θ) (rec0 E p (NtopOf p) x).J0 := by
    rw [← hv, hopt, hv]
    have := LP.le_lpVal E (v := E.uState θ) (LP.concealJ_mem E (naiveBelief_simplex' E hS).1)
    rw [LP.lpObj_concealJ, hb] at this
    rw [hb]
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp)]; simp
  show E.uState θ ≤ (p 0).toReal * lval E (rec0 E p (NtopOf p) x).l +
    RmE p (NtopOf p) * ∑ θ', naiveBelief E [x] θ' * max (E.uState θ')
      (lval E (rec0 E p (NtopOf p) x).l) +
    RtE p (NtopOf p) * LP.lpObj E (lval E (rec0 E p (NtopOf p) x).l) (rec0 E p (NtopOf p) x).J0
  rw [hv, hb, Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp), Pi.single_eq_same,
    one_mul, max_self]
  have e : E.uState θ = (p 0).toReal * E.uState θ + RmE p (NtopOf p) * E.uState θ +
      RtE p (NtopOf p) * E.uState θ := by rw [← add_mul, ← add_mul, hsum, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hL (RtE_nonneg p (NtopOf p))]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A]
structure HeadOK (d : DData Θ A) (E : Environment Θ A) (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    Prop where
  hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1
  hfp1 : ∀ θ, E.uState θ < d.vL x → d.cL x θ = 1
  hfp0 : ∀ θ, d.vL x < E.uState θ → d.cL x θ = 0
  hmRev : 1 ≤ d.m x → ¬ Revealed [x]
  hImit : 1 ≤ d.m x → imitVal E d [x] ≤ d.vH x
  hJ : (St [x]).Nonempty → d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x]) ∧
    LP.lpObj E (vJ d [x]) (d.Jf [x]) = LP.lpVal E (vJ d [x]) (naiveBelief E [x])
  hvrev : ∀ θ, St [x] = {θ} → d.vL x = E.uState θ
  hvLH : d.vL x ≤ d.vH x
  hw : 0 ≤ d.wI x ∧ d.wI x ≤ 1 ∧ d.wI x * (d.vH x - imitVal E d [x]) = 0
  hHM : 1 ≤ d.m x → (recvInfo p (hmD d x)).Nonempty →
    E.uBar (recvBelief (νD E p d) p (hmD d x)) = d.vH x
  hlx : (recvInfo p [x]).Nonempty → ∀ a, d.lx x a ≠ 0 →
    a ∈ E.Astar (recvBelief (νD E p d) p [x])
variable {E : Environment Θ A} {p : PMF ℕ} {σ0 : Experiment Θ}
  {H : Experiment Θ × ℕ → HeadData Θ A}
theorem seqHyp_mkD (hOK : ∀ x, HeadOK (mkD E σ0 (NtopOf p) H) E p x) :
    SeqHyp (mkD E σ0 (NtopOf p) H) E p := by
  set d := mkD E σ0 (NtopOf p) H
  have hDom : DomHyp E p d :=
    ⟨fun x hm => (hOK x).hvLH, fun x hm => (hOK x).hImit hm, NtopOf_max p⟩
  have hId : IdHyp d E p := by
    refine ⟨fun t hpt hnt => NtopOf_above p hpt hnt, fun x _ => ?_, fun x hm => (hOK x).hHM hm⟩
    simp only [recvValue, αD, List.length_singleton, if_true]; rfl
  have hDisc : DiscHyp d E := by
    refine ⟨fun x => (hOK x).hc, fun x => (hOK x).hfp1, fun x => (hOK x).hfp0,
      fun x hm => (hOK x).hmRev hm, fun x hm => (hOK x).hvLH, ?_⟩
    refine hJopt_mkD (fun x hS => ?_)
    have := (hOK x).hJ hS
    exact this
  exact ⟨hDom, hId, hDisc, fun x θ hθ => (hOK x).hvrev θ hθ, fun x => (hOK x).hvLH,
    fun x => (hOK x).hw, fun x hne a ha => (hOK x).hlx hne a ha⟩
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A]
structure Rec0OK (E : Environment Θ A) (p : PMF ℕ) (Ntop : Option ℕ) (x : Experiment Θ × ℕ)
    (r : HeadData Θ A) : Prop where
  hm : r.m = 0
  hc : ∀ θ, 0 ≤ r.cL θ ∧ r.cL θ ≤ 1
  hfp1 : ∀ θ, E.uState θ < lval E r.l → r.cL θ = 1
  hfp0 : ∀ θ, lval E r.l < E.uState θ → r.cL θ = 0
  hvH : r.vH = lval E r.l
  hw : r.wI = 0
  hrev : ∀ θ, St [x] = {θ} → lval E r.l = E.uState θ ∧ ∀ a, r.l a ≠ 0 → a ∈ E.Astar (Pi.single θ 1)
  hJ : (St [x]).Nonempty → r.J0 ∈ LP.jointSet E (naiveBelief E [x]) ∧
    LP.lpObj E (lval E r.l) r.J0 = LP.lpVal E (lval E r.l) (naiveBelief E [x])
  hfix : ¬ Revealed [x] → (recvInfo p [x]).Nonempty →
    0 < ∑ θ, numB (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x]) r.cL r.J0 θ ∧
    ∀ a, r.l a ≠ 0 → a ∈ E.Astar (numB (p 0).toReal (RmE p Ntop) (RtE p Ntop) (naiveBelief E [x])
      r.cL r.J0)
variable {E : Environment Θ A} {p : PMF ℕ} {σ0 : Experiment Θ}
  {H : Experiment Θ × ℕ → HeadData Θ A}
theorem Astar_numB_div {π : Θ → ℝ} (hpos : 0 < ∑ θ, π θ) :
    E.Astar (fun θ => π θ / ∑ θ', π θ') = E.Astar π := Astar_div E hpos π
theorem headOK_rec0 {x : Experiment Θ × ℕ} (hR : Rec0OK E p (NtopOf p) x (H x))
    (hDom : DomHyp E p (mkD E σ0 (NtopOf p) H)) :
    HeadOK (mkD E σ0 (NtopOf p) H) E p x := by
  classical
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = 0 := hR.hm
  have hvL : d.vL x = lval E (H x).l := rfl
  refine ⟨hR.hc, hR.hfp1, hR.hfp0, fun h => by omega, fun h => by omega, fun hS => ?_,
    fun θ hθ => (hR.hrev θ hθ).1, le_of_eq hR.hvH.symm, ?_, fun h => by omega, ?_⟩
  · have hJx : d.Jf [x] = (H x).J0 := by
      show (if ([x] : Hist Θ).length = 1 then (H (hd [x])).J0 else
        optJ E (vJ (mkD0 E σ0 (NtopOf p) H) [x]) (naiveBelief E [x])) = _
      rw [if_pos List.length_singleton]; rfl
    have h0 : d.m (hd [x]) = 0 := hm
    rw [vJ_m0 h0, hJx]
    exact hR.hJ hS
  · have hw : d.wI x = 0 := hR.hw
    rw [hw]; norm_num
  · intro hne a ha
    have hsupp := suppIn_recvD E p d hne
    by_cases hr : Revealed [x]
    · obtain ⟨θ, hθ⟩ := hr
      have hμ := simplex_single (hθ ▸ hsupp)
      rw [hμ]
      exact (hR.hrev θ hθ).2 a ha
    · have hS := St_nonempty_of_suppIn' hsupp
      have hZ := sum_naiveLik_pos E hS
      obtain ⟨hJ, -⟩ := hR.hJ hS
      have hJ' : d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x]) := hJ
      have hc : ∀ θ, 0 ≤ d.cL x θ ∧ d.cL x θ ≤ 1 := hR.hc
      obtain ⟨hpos, hA⟩ := hR.hfix hr hne
      have e1 : (revW d E p x).toReal = RmE p (NtopOf p) := by
        rw [revW_m0 _ E p hm hr]
        unfold RmE; congr 1; refine tsum_congr fun t => ?_
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1) | (exfalso; exact h1 h2)
      have e2 : (topW d E p x).toReal = RtE p (NtopOf p) := by
        rw [topW_m0 _ E p hm hr]
        unfold RtE; congr 1; refine tsum_congr fun t => ?_
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1) | (exfalso; exact h1 h2)
      have hpos' : 0 < ∑ θ, numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal
          (naiveBelief E [x]) (d.cL x) (d.Jf [x]) θ := by
        rw [e1, e2]; exact hpos
      have hb : recvBelief (νD E p d) p [x] = fun θ =>
          numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal (naiveBelief E [x])
            (d.cL x) (d.Jf [x]) θ / ∑ θ', numB (p 0).toReal (revW d E p x).toReal
              (topW d E p x).toReal (naiveBelief E [x]) (d.cL x) (d.Jf [x]) θ' :=
        funext fun θ => recvBelief_headD_real d E p hDom hr hc hJ' hZ hpos' θ
      rw [hb, Astar_numB_div hpos', e1, e2]
      exact hA a ha
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A)
theorem recvPayoff_single (θ : Θ) (a : A) : E.recvPayoff (Pi.single θ 1) a = E.ur θ a := by
  unfold Environment.recvPayoff
  rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [h]) (by simp)]; simp
open Classical in
noncomputable def noConceal (J : Θ → Option A → ℝ) : Θ → Option A → ℝ := fun θ o =>
  match o with
  | none => 0
  | some a => J θ (some a) + if a = bestU E (Pi.single θ 1) then J θ none else 0
theorem exists_opt_noConceal {v : ℝ} {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ)
    (hv : ∀ θ, b θ ≠ 0 → v ≤ E.uState θ) :
    ∃ J ∈ LP.jointSet E b, LP.lpObj E v J = LP.lpVal E v b ∧ ∀ θ, J θ none = 0 := by
  classical
  obtain ⟨J0, hJ0, hopt⟩ := LP.exists_opt E v hb
  set J := noConceal E J0
  have hJ : J ∈ LP.jointSet E b := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
    · cases o with
      | none => exact le_refl _
      | some a =>
        show 0 ≤ J0 θ (some a) + _
        exact add_nonneg (hJ0.1 θ _) (by split_ifs; exact hJ0.1 θ none; exact le_refl _)
    · rw [← hJ0.2.1 θ, Fintype.sum_option, Fintype.sum_option]
      simp only [J, noConceal, zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · show 0 ≤ ∑ θ, (J0 θ (some a) + if a = bestU E (Pi.single θ 1) then J0 θ none else 0) *
        (E.ur θ a - E.ur θ a')
      simp_rw [add_mul, Finset.sum_add_distrib]
      refine add_nonneg (hJ0.2.2 a a') (Finset.sum_nonneg fun θ _ => ?_)
      split_ifs with h
      · refine mul_nonneg (hJ0.1 θ none) ?_
        have := bestU_mem E (Pi.single θ 1) a'
        rw [← h, recvPayoff_single, recvPayoff_single] at this
        linarith
      · rw [zero_mul]
  refine ⟨J, hJ, le_antisymm (LP.le_lpVal E hJ) ?_, fun θ => rfl⟩
  rw [← hopt]
  unfold LP.lpObj
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [J, noConceal, LP.val, zero_mul, zero_add, add_mul, Finset.sum_add_distrib]
  have e : ∑ a, (if a = bestU E (Pi.single θ 1) then J0 θ none else 0) * E.us a =
      J0 θ none * E.uState θ := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, if_true]
    rw [us_bestU]; rfl
  rw [e]
  by_cases hb0 : b θ = 0
  · have : J0 θ none = 0 :=
      le_antisymm ((LP.jointSet_bound E hJ0 θ none).trans_eq hb0) (hJ0.1 θ none)
    rw [this]; simp
  · have := mul_le_mul_of_nonneg_left (hv θ hb0) (hJ0.1 θ none)
    linarith
variable (d : DData Θ A) (p : PMF ℕ)
theorem hempty_of (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hp0 : p 0 = 0) (hc0 : ∀ θ ∈ St [x], d.cL x θ = 0)
    (hJ0 : ∀ θ ∈ St [x], ejAt E d [x] θ (ocode Θ (none : Option A)) = 0) :
    ∀ P ∈ recvInfo p [x], devs (GD E d) P ≠ prefDevs (GD E d) 0 [x] := by
  intro P hP hdev
  have hF := hP.1
  have hF0 : Feas0 p P.t P.hs P.D := ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩
  have hpos : ∀ y ∈ P.hs, y.1 P.θ y.2 ≠ 0 := hF.2.2.2.1
  have hdev' : devsQ (sigD E d) P.t P.hs P.D = prefDevs (sigD E d) P.t [x] := by
    rw [prefDevs_single]; exact hdev
  rcases classify_headD d E H hnr hF0 hP.2 hdev' hpos with ⟨h1, -, -⟩ | ⟨h1, h1', h2, h3⟩ |
    ⟨h1, h1', h2, h3⟩
  · exact hF.1 (h1 ▸ hp0)
  · have hθ : P.θ ∈ St [x] := mem_St.2 fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      exact hpos _ (by rw [h2]; simp)
    have hd := hdev'
    rw [h2, h3] at hd
    have := (expDevs_of_head d E hd).2.2
    unfold discDevs at this
    have hz : (sigD E d).disclose P.t [x, (revE, code P.θ)] ∅ = 0 := by
      show discD E d P.t [x, (revE, code P.θ)] ∅ = 0
      rw [discD_rev d E h1', decode_code, hc0 _ hθ]
      rw [mixD_empty le_rfl zero_le_one, ENNReal.ofReal_zero]
    rw [if_pos hz] at this
    simp at this
  · have hθ : P.θ ∈ St [x] := mem_St.2 fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      exact hpos _ (by rw [h2]; simp [cHD])
    exact hpos (ejAt E d [x], ocode Θ (none : Option A)) (by rw [h2]; simp [cHD]) (hJ0 _ hθ)
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A)
open Classical in
noncomputable def Jnc (v : ℝ) (b : Θ → ℝ) : Θ → Option A → ℝ :=
  if h : ∃ J ∈ LP.jointSet E b, LP.lpObj E v J = LP.lpVal E v b ∧ ∀ θ, J θ none = 0 then
    Classical.choose h
  else optJ E v b
theorem Jnc_spec {v : ℝ} {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    Jnc E v b ∈ LP.jointSet E b ∧ LP.lpObj E v (Jnc E v b) = LP.lpVal E v b := by
  unfold Jnc
  split_ifs with h
  · exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  · exact optJ_spec E hb
theorem Jnc_none {v : ℝ} {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) (hv : ∀ θ, b θ ≠ 0 → v ≤ E.uState θ)
    (θ : Θ) : Jnc E v b θ none = 0 := by
  have h := exists_opt_noConceal E hb hv
  unfold Jnc
  rw [dif_pos h]
  exact (Classical.choose_spec h).2.2 θ
noncomputable def recU (x : Experiment Θ × ℕ) : HeadData Θ A :=
  { m := 0, l := PMF.pure (bestU E (Pi.single (thG E [x]) 1)),
    vH := E.uState (thG E [x]), cL := thr E (E.uState (thG E [x])), wI := 0, th0 := thG E [x],
    J0 := Jnc E (E.uState (thG E [x])) (naiveBelief E [x]) }
variable {E} {p : PMF ℕ} {σ0 : Experiment Θ} {H : Experiment Θ × ℕ → HeadData Θ A}
theorem lval_recU (x : Experiment Θ × ℕ) : lval E (recU E x).l = E.uState (thG E [x]) := by
  rw [show (recU E x).l = PMF.pure (bestU E (Pi.single (thG E [x]) 1)) from rfl, lval_pure,
    us_bestU]; rfl
theorem headOK_recU (hp0 : p 0 = 0) {x : Experiment Θ × ℕ} (hH : H x = recU E x)
    (hDom : DomHyp E p (mkD E σ0 (NtopOf p) H)) :
    HeadOK (mkD E σ0 (NtopOf p) H) E p x := by
  classical
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = 0 := by show (H x).m = 0; rw [hH]; rfl
  have hvL : d.vL x = E.uState (thG E [x]) := by
    show lval E (H x).l = _; rw [hH, lval_recU]
  have hcL : d.cL x = thr E (E.uState (thG E [x])) := by show (H x).cL = _; rw [hH]; rfl
  have hJx : d.Jf [x] = Jnc E (E.uState (thG E [x])) (naiveBelief E [x]) := by
    show (if ([x] : Hist Θ).length = 1 then (H (hd [x])).J0 else
      optJ E (vJ (mkD0 E σ0 (NtopOf p) H) [x]) (naiveBelief E [x])) = _
    rw [if_pos List.length_singleton]; show (H x).J0 = _; rw [hH]; rfl
  have hb0 : ∀ θ, 0 ≤ naiveBelief E [x] θ := fun θ => naiveBelief_nonneg' E x θ
  refine ⟨fun θ => ?_, fun θ h => ?_, fun θ h => ?_, fun h => by omega, fun h => by omega,
    fun hS => ?_, fun θ hθ => ?_, ?_, ?_, fun h => by omega, ?_⟩
  · rw [hcL]; simp only [thr]; split_ifs <;> norm_num
  · rw [hcL]; simp only [thr]; rw [if_pos (hvL ▸ h)]
  · rw [hcL]; simp only [thr]; rw [if_neg (not_lt.2 (hvL ▸ h).le)]
  · have h0 : d.m (hd [x]) = 0 := hm
    rw [vJ_m0 h0, hJx, show d.vL (hd [x]) = d.vL x from rfl, hvL]
    exact Jnc_spec E hb0
  · rw [hvL]
    have := (thG_spec E (show (St [x]).Nonempty by rw [hθ]; simp)).1
    rw [hθ, Finset.mem_singleton] at this
    rw [this]
  · show d.vL x ≤ (H x).vH
    rw [hvL, hH]; rfl
  · have hw : d.wI x = 0 := by show (H x).wI = 0; rw [hH]; rfl
    rw [hw]; norm_num
  · intro hne a ha
    have hl : d.lx x = PMF.pure (bestU E (Pi.single (thG E [x]) 1)) := by
      show (H x).l = _; rw [hH]; rfl
    rw [hl, PMF.pure_apply] at ha
    have ha' : a = bestU E (Pi.single (thG E [x]) 1) := by
      by_contra h; exact ha (if_neg h)
    subst ha'
    have hsupp := suppIn_recvD E p d hne
    have hS := St_nonempty_of_suppIn' hsupp
    by_cases hr : Revealed [x]
    · obtain ⟨θ, hθ⟩ := hr
      have hμ := simplex_single (hθ ▸ hsupp)
      have := (thG_spec E hS).1
      rw [hθ, Finset.mem_singleton] at this
      rw [hμ, ← this]
      exact bestU_mem E _
    · have hth0 : d.th0 x = thG E [x] := by show (H x).th0 = _; rw [hH]; rfl
      have hmin : ∀ θ, naiveBelief E [x] θ ≠ 0 → E.uState (thG E [x]) ≤ E.uState θ :=
        fun θ h => thG_le E hS (mem_St_of_naiveBelief E h)
      have hc0 : ∀ θ ∈ St [x], d.cL x θ = 0 := fun θ hθ => by
        rw [hcL]; simp only [thr]; rw [if_neg (not_lt.2 (thG_le E hS hθ))]
      have hJ0 : ∀ θ ∈ St [x], ejAt E d [x] θ (ocode Θ (none : Option A)) = 0 := by
        intro θ hθ
        have hpos : 0 < naiveBelief E [x] θ := naiveBelief_pos E hθ
        obtain ⟨hJ, -⟩ := Jnc_spec E (v := E.uState (thG E [x])) hb0
        have hJ' : d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x]) := by rw [hJx]; exact hJ
        show ejE (d.Jf [x]) (naiveBelief E [x]) θ (ocode Θ (none : Option A)) = 0
        rw [ejE_apply_ocode hpos (hJ'.1 θ) (hJ'.2.1 θ) none, hJx, Jnc_none E hb0 hmin θ,
          zero_div, ENNReal.ofReal_zero]
      have ht : ∃ t, 1 ≤ t ∧ p t ≠ 0 ∧ (d.m x = 0 ∨ t ≤ d.m x) := by
        obtain ⟨t, ht⟩ := p.support_nonempty
        refine ⟨t, ?_, ht, Or.inl hm⟩
        by_contra h0
        have : t = 0 := by omega
        subst this; exact ht hp0
      have hbel := recvBelief_head_des d E p hS hth0 (by rw [hth0]; exact hvL)
        (hempty_of E d p hDom hr hp0 hc0 hJ0) ht
      have : recvBelief (νD E p d) p [x] = Pi.single (thG E [x]) 1 := by
        funext θ; rw [hbel θ, hth0]; simp [Pi.single_apply]
      rw [this]; exact bestU_mem E _
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA Filter Topology
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A)
open Classical in
noncomputable def mU (b : Θ → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun θ => b θ ≠ 0).Nonempty then
    (Finset.univ.filter fun θ => b θ ≠ 0).inf' h E.uState
  else 0
theorem mU_le {b : Θ → ℝ} {θ : Θ} (hθ : b θ ≠ 0) : mU E b ≤ E.uState θ := by
  classical
  have hm : θ ∈ Finset.univ.filter fun θ => b θ ≠ 0 := by simp [hθ]
  unfold mU; rw [dif_pos ⟨θ, hm⟩]
  exact Finset.inf'_le _ hm
theorem mU_attained {b : Θ → ℝ} (h : ∃ θ, b θ ≠ 0) : ∃ θ, b θ ≠ 0 ∧ mU E b = E.uState θ := by
  classical
  obtain ⟨θ0, h0⟩ := h
  have hne : (Finset.univ.filter fun θ => b θ ≠ 0).Nonempty := ⟨θ0, by simp [h0]⟩
  obtain ⟨θ, hθ, he⟩ := Finset.exists_mem_eq_inf' hne E.uState
  refine ⟨θ, by simpa using hθ, ?_⟩
  unfold mU; rw [dif_pos hne, he]
theorem mU_mono {b b0 : Θ → ℝ} (h0 : ∃ θ, b0 θ ≠ 0) (h : ∀ θ, b0 θ ≠ 0 → b θ ≠ 0) :
    mU E b ≤ mU E b0 := by
  obtain ⟨θ, hθ, he⟩ := mU_attained E h0
  rw [he]; exact mU_le E (h θ hθ)
theorem mU_naive {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) :
    mU E (naiveBelief E [x]) = E.uState (thG E [x]) := by
  have hg := (thG_spec E hS).1
  refine le_antisymm (mU_le E (naiveBelief_pos E hg).ne') ?_
  obtain ⟨θ, hθ, he⟩ := mU_attained E ⟨_, (naiveBelief_pos E hg).ne'⟩
  rw [he]; exact thG_le E hS (mem_St_of_naiveBelief E hθ)
noncomputable def W00 (pm pN : ℝ) (b : Θ → ℝ) : ℝ :=
  pm * ∑ θ, b θ * E.uState θ + pN * LP.lpVal E (mU E b) b
theorem W00_usc {pm pN : ℝ} (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) :
    UpperSemicontinuousOn (W00 E pm pN) (stdSimplex ℝ Θ) := by
  intro b0 hb0 y hy
  set c0 := pm * ∑ θ, b0 θ * E.uState θ
  have hlin : Continuous fun b : Θ → ℝ => pm * ∑ θ, b θ * E.uState θ := by fun_prop
  set L0 := LP.lpVal E (mU E b0) b0
  have hy' : c0 + pN * L0 < y := hy
  set ε := (y - (c0 + pN * L0)) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have h1 : ∀ᶠ b in 𝓝[stdSimplex ℝ Θ] b0, pm * ∑ θ, b θ * E.uState θ < c0 + ε :=
    nhdsWithin_le_nhds (hlin.continuousAt.eventually (gt_mem_nhds (by linarith)))
  have hcont := (LP.lpVal_continuousOn E) (mU E b0, b0) ⟨Set.mem_univ _, hb0⟩
  have hL : ∀ᶠ b in 𝓝[stdSimplex ℝ Θ] b0, pN * LP.lpVal E (mU E b0) b < pN * L0 + ε := by
    have hc2 : ContinuousWithinAt (fun b : Θ → ℝ => LP.lpVal E (mU E b0) b) (stdSimplex ℝ Θ) b0 :=
      hcont.comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun b hb => ⟨Set.mem_univ _, hb⟩)
    have hc3 : ContinuousWithinAt (fun b : Θ → ℝ => pN * LP.lpVal E (mU E b0) b)
        (stdSimplex ℝ Θ) b0 := continuousWithinAt_const.mul hc2
    exact hc3.eventually (gt_mem_nhds (by linarith))
  have hsupp : ∀ᶠ b in 𝓝[stdSimplex ℝ Θ] b0, ∀ θ, b0 θ ≠ 0 → b θ ≠ 0 := by
    refine nhdsWithin_le_nhds ?_
    show ∀ᶠ b in 𝓝 b0, ∀ θ, b0 θ ≠ 0 → b θ ≠ 0
    refine Filter.eventually_all.2 fun θ => ?_
    by_cases h : b0 θ = 0
    · exact Filter.Eventually.of_forall fun b h' => absurd h h'
    · have : ∀ᶠ b : Θ → ℝ in 𝓝 b0, b θ ≠ 0 :=
        ((continuous_apply θ).continuousAt.eventually (isOpen_ne.mem_nhds h))
      exact this.mono fun b hb _ => hb
  have hne0 : ∃ θ, b0 θ ≠ 0 := by
    by_contra hc; push_neg at hc
    have := hb0.2; simp [hc] at this
  filter_upwards [h1, hL, hsupp, self_mem_nhdsWithin] with b hb1 hbL hbs hbS
  have hmono : LP.lpVal E (mU E b) b ≤ LP.lpVal E (mU E b0) b :=
    lpVal_mono_v E (mU_mono E hne0 hbs) hbS
  show pm * ∑ θ, b θ * E.uState θ + pN * LP.lpVal E (mU E b) b < y
  have := mul_le_mul_of_nonneg_left hmono hpN
  linarith
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem abs_lpObj_le {v : ℝ} (hv : |v| ≤ UB E) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ)
    {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b) : |LP.lpObj E v J| ≤ UB E := by
  unfold LP.lpObj
  calc |∑ θ, ∑ o, J θ o * LP.val E v o| ≤ ∑ θ, ∑ o, |J θ o * LP.val E v o| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ θ, ∑ o, J θ o * UB E := Finset.sum_le_sum fun θ _ => Finset.sum_le_sum
        fun o _ => by
          rw [abs_mul, abs_of_nonneg (hJ.1 θ o)]
          refine mul_le_mul_of_nonneg_left ?_ (hJ.1 θ o)
          cases o with
          | none => exact hv
          | some a => exact abs_us_le E a
    _ = UB E := by
        simp_rw [← Finset.sum_mul, hJ.2.1]
        first | rw [hb.2, one_mul] | rw [← Finset.sum_mul, hb.2, one_mul]
theorem abs_lpVal_le {v : ℝ} (hv : |v| ≤ UB E) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    |LP.lpVal E v b| ≤ UB E := by
  obtain ⟨J, hJ, he⟩ := LP.exists_opt E v hb.1
  rw [← he]; exact abs_lpObj_le E hv hb hJ
theorem abs_mU_le (b : Θ → ℝ) : |mU E b| ≤ UB E := by
  by_cases h : ∃ θ, b θ ≠ 0
  · obtain ⟨θ, -, he⟩ := mU_attained E h
    rw [he]; exact abs_uState_le' E θ
  · push_neg at h
    have : mU E b = 0 := by
      classical
      unfold mU; rw [dif_neg]; rintro ⟨θ, hθ⟩; simp [h θ] at hθ
    rw [this, abs_zero]; unfold UB; positivity
theorem abs_W00_le {pm pN : ℝ} (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) (hs : pm + pN ≤ 1) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) : |W00 E pm pN b| ≤ UB E := by
  have h1 : |∑ θ, b θ * E.uState θ| ≤ UB E := by
    calc |∑ θ, b θ * E.uState θ| ≤ ∑ θ, |b θ * E.uState θ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ θ, b θ * UB E := Finset.sum_le_sum fun θ _ => by
          rw [abs_mul, abs_of_nonneg (hb.1 θ)]
          exact mul_le_mul_of_nonneg_left (abs_uState_le' E θ) (hb.1 θ)
      _ = UB E := by rw [← Finset.sum_mul, hb.2, one_mul]
  have h2 := abs_lpVal_le E (abs_mU_le E b) hb
  have hU : 0 ≤ UB E := le_trans (abs_nonneg _) h1
  unfold W00
  calc |pm * ∑ θ, b θ * E.uState θ + pN * LP.lpVal E (mU E b) b|
      ≤ pm * UB E + pN * UB E := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hpm]; exact mul_le_mul_of_nonneg_left h1 hpm
        · rw [abs_mul, abs_of_nonneg hpN]; exact mul_le_mul_of_nonneg_left h2 hpN
    _ ≤ UB E := by nlinarith
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
noncomputable def dLoc (x : Experiment Θ × ℕ) (r : HeadData Θ A) : DData Θ A :=
  mkD E x.1 (NtopOf p) (fun _ => r)
noncomputable def recVal (r : HeadData Θ A) (x : Experiment Θ × ℕ) (b : Θ → ℝ) : ℝ :=
  ∑' t, (p t).toReal * typeBound (dLoc E p x r) E x t b
def DomLoc (x : Experiment Θ × ℕ) (r : HeadData Θ A) : Prop :=
  (1 ≤ r.m → lval E r.l ≤ r.vH) ∧ (1 ≤ r.m → imitVal E (dLoc E p x r) [x] ≤ r.vH)
def LocOK (x : Experiment Θ × ℕ) (r : HeadData Θ A) : Prop :=
  ∀ (σ0 : Experiment Θ) (H : Experiment Θ × ℕ → HeadData Θ A), H x = r →
    DomHyp E p (mkD E σ0 (NtopOf p) H) → HeadOK (mkD E σ0 (NtopOf p) H) E p x
theorem imitVal_loc {σ0 : Experiment Θ} {H : Experiment Θ × ℕ → HeadData Θ A}
    (x : Experiment Θ × ℕ) :
    imitVal E (mkD E σ0 (NtopOf p) H) [x] = imitVal E (dLoc E p x (H x)) [x] := rfl
theorem domHyp_of_loc {σ0 : Experiment Θ} {H : Experiment Θ × ℕ → HeadData Θ A}
    (hD : ∀ x, DomLoc E p x (H x)) : DomHyp E p (mkD E σ0 (NtopOf p) H) :=
  ⟨fun x hm => (hD x).1 hm, fun x hm => by rw [imitVal_loc]; exact (hD x).2 hm, NtopOf_max p⟩
theorem headVal_loc {σ0 : Experiment Θ} {H : Experiment Θ × ℕ → HeadData Θ A}
    (S : SeqHyp (mkD E σ0 (NtopOf p) H) E p) {σ : Experiment Θ} {s : ℕ}
    (hP : probOut E.π0 σ s ≠ 0) :
    headVal E p (GD E (mkD E σ0 (NtopOf p) H)) (αD E p (mkD E σ0 (NtopOf p) H)) σ s =
      recVal E p (H (σ, s)) (σ, s) (postOf E.π0 σ s) := by
  rw [headVal_eq _ E p S hP]; rfl
theorem pebe_gen {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C)
    (Roff : Experiment Θ × ℕ → HeadData Θ A)
    (hRoff : ∀ x, LocOK E p x (Roff x) ∧ DomLoc E p x (Roff x))
    (hoffV : ∀ σ s, probOut E.π0 σ s ≠ 0 →
      recVal E p (Roff (σ, s)) (σ, s) (postOf E.π0 σ s) ≤ W (postOf E.π0 σ s))
    (Ron : (Θ → ℝ) → Experiment Θ × ℕ → HeadData Θ A)
    (hRon : ∀ x, (St [x]).Nonempty →
      LocOK E p x (Ron (naiveBelief E [x]) x) ∧ DomLoc E p x (Ron (naiveBelief E [x]) x) ∧
        W (naiveBelief E [x]) ≤ recVal E p (Ron (naiveBelief E [x]) x) x (naiveBelief E [x])) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ Cv W E.π0 ≤ senderPayoff E p σs α := by
  classical
  have hπ := prior_simplex' E
  obtain ⟨x, hx, hmax⟩ := exists_max hW hC hπ
  have hCv : Cv W E.π0 = F W x := Cv_eq hx hmax
  obtain ⟨⟨hw1, -⟩, hb⟩ := hx.1
  have hw : ∀ i, 0 ≤ x.1 i := hw1
  have hb' : ∀ i, x.2 i ∈ stdSimplex ℝ Θ := fun i => hb i (Set.mem_univ i)
  have hs : ∀ θ, ∑ i, x.1 i * x.2 i θ = E.π0 θ := hx.2
  set σs := splitX hw hb' hs
  set H : Experiment Θ × ℕ → HeadData Θ A := fun y =>
    if y.1 = σs ∧ (St [y]).Nonempty then Ron (naiveBelief E [y]) y else Roff y with hHdef
  have hHon : ∀ y, y.1 = σs → (St [y]).Nonempty → H y = Ron (naiveBelief E [y]) y :=
    fun y h1 h2 => by simp only [hHdef]; rw [if_pos ⟨h1, h2⟩]
  have hHoff : ∀ y, y.1 ≠ σs → H y = Roff y :=
    fun y h1 => by simp only [hHdef]; rw [if_neg (fun h => h1 h.1)]
  have hLoc : ∀ y, LocOK E p y (H y) ∧ DomLoc E p y (H y) := by
    intro y
    by_cases h : y.1 = σs ∧ (St [y]).Nonempty
    · rw [hHon y h.1 h.2]; exact ⟨(hRon y h.2).1, (hRon y h.2).2.1⟩
    · have : H y = Roff y := by simp only [hHdef]; rw [if_neg h]
      rw [this]; exact hRoff y
  have hDom : DomHyp E p (mkD E σs (NtopOf p) H) := domHyp_of_loc E p fun y => (hLoc y).2
  have S : SeqHyp (mkD E σs (NtopOf p) H) E p :=
    seqHyp_mkD fun y => (hLoc y).1 σs H rfl hDom
  set d := mkD E σs (NtopOf p) H
  have hon : Cv W E.π0 ≤ ∑' s, probOut E.π0 d.σ0 s * headVal E p (GD E d) (αD E p d) d.σ0 s := by
    rw [hCv]
    refine sum_splitX_ge hπ hw hb' hs _ W fun i hi => ?_
    have hP : probOut E.π0 σs i ≠ 0 := by rw [probOut_splitX hπ hw hb' hs]; exact hi
    have hS := St_head_ne E hP
    have hnb : naiveBelief E [(σs, (i : ℕ))] = x.2 i := by
      rw [naiveBelief_head]; exact postOf_splitX hπ hw hb' hs i hi
    show W (x.2 i) ≤ headVal E p (GD E d) (αD E p d) σs i
    rw [headVal_loc E p S hP, hHon _ rfl hS, ← naiveBelief_head E (σs, (i : ℕ)), ← hnb]
    exact (hRon _ hS).2.2
  refine ⟨GD E d, αD E p d, νD E p d, pebeD' d E p S hW hC (fun σ0 s hne hP => ?_) hon, ?_⟩
  · rw [headVal_loc E p S hP, hHoff (σ0, s) hne]
    exact hoffV σ0 s hP
  · rw [payoff_pure E p (GD E d) (αD E p d) rfl]
    exact hon
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem recVal_m0 {r : HeadData Θ A} (hm : r.m = 0) (x : Experiment Θ × ℕ) (b : Θ → ℝ) :
    recVal E p r x b = (p 0).toReal * lval E r.l +
      RmE p (NtopOf p) * ∑ θ, b θ * max (E.uState θ) (lval E r.l) +
      RtE p (NtopOf p) * LP.lpVal E (lval E r.l) b := by
  classical
  set d := dLoc E p x r
  have hm' : d.m x = 0 := hm
  have e : ∀ t, typeBound d E x t b =
      if t = 0 then lval E r.l else if d.Ntop = some t then LP.lpVal E (lval E r.l) b
      else ∑ θ, b θ * max (E.uState θ) (lval E r.l) := by
    intro t
    unfold typeBound Gt Gn
    rw [Gg_m0 hm', Gg_m0 hm']
    by_cases h0 : t = 0
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : d.Ntop = some t
      · rw [if_pos (show IsTop d t from h1), if_pos h1]; rfl
      · rw [if_neg (show ¬ IsTop d t from h1), if_neg h1]; rfl
  show ∑' t, (p t).toReal * typeBound d E x t b = _
  rw [tsum_congr (fun t => congrArg _ (e t))]
  rw [tsum_three p (fun t => d.Ntop = some t)]
  have e1 : (∑' t, if t = 0 ∨ d.Ntop = some t then 0 else p t).toReal = RmE p (NtopOf p) := by
    unfold RmE; congr 1
  have e2 : (∑' t, if t = 0 ∨ ¬ d.Ntop = some t then 0 else p t).toReal = RtE p (NtopOf p) := by
    unfold RtE; congr 1
  rw [e1, e2]
theorem domLoc_m0 {r : HeadData Θ A} (hm : r.m = 0) (x : Experiment Θ × ℕ) : DomLoc E p x r :=
  ⟨fun h => by omega, fun h => by omega⟩
theorem locOK_rec0 {x : Experiment Θ × ℕ} {r : HeadData Θ A} (hR : Rec0OK E p (NtopOf p) x r) :
    LocOK E p x r := fun σ0 H hH hD => headOK_rec0 (hH ▸ hR) hD
theorem locOK_recU (hp0 : p 0 = 0) (x : Experiment Θ × ℕ) : LocOK E p x (recU E x) :=
  fun σ0 H hH hD => headOK_recU hp0 hH hD
theorem rec0OK_of_recOK (hp0 : p 0 ≠ 0) {x : Experiment Θ × ℕ} {r : HeadData Θ A}
    (hR : RecOK E p (NtopOf p) x r) : Rec0OK E p (NtopOf p) x r := by
  have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
  refine ⟨hR.hm, hR.hc, hR.hfp1, hR.hfp0, hR.hvH, hR.hw, fun θ hθ => ?_, hR.hJ, fun hr hne => ?_⟩
  · obtain ⟨h1, h2⟩ := hR.hrev θ hθ
    refine ⟨h1, fun a ha => ?_⟩
    rw [h2, PMF.pure_apply] at ha
    split_ifs at ha with hab
    · rw [hab]; exact bestU_mem E _
    · exact absurd rfl ha
  · have hS : (St [x]).Nonempty := St_nonempty_of_suppIn' (suppIn_recvD E p (mkD E (x.1) (NtopOf p)
      (fun _ => r)) hne)
    obtain ⟨hJ, hA⟩ := hR.hfix hp0 hr hS
    have hb := naiveBelief_simplex' E hS
    have hpos := numB_sum_pos' hp0' (RmE_nonneg p (NtopOf p)) (RtE_nonneg p (NtopOf p)) hb hR.hc
      (fun θ => hJ.1 θ none)
    refine ⟨hpos, fun a ha => ?_⟩
    have h := hA a ha
    unfold betaB at h
    rw [numBc_eq hR.hc (fun θ => hJ.1 θ none), Astar_numB_div hpos] at h
    exact h
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem tsum_ge_single (q : PMF ℕ) (n : ℕ) {f : ℕ → ℝ} {K : ℝ} (hK : ∀ t, |f t| ≤ K) :
    (q n).toReal * f n - (1 - (q n).toReal) * K ≤ ∑' t, (q t).toReal * f t := by
  classical
  have hsq := pmf_summable_toReal q
  have hs : Summable fun t => (q t).toReal * f t :=
    Summable.of_norm_bounded (hsq.mul_right K) fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hK t) ENNReal.toReal_nonneg
  rw [hs.tsum_eq_add_tsum_ite n]
  have hsK : Summable fun t => if t = n then (0 : ℝ) else -((q t).toReal * K) := by
    have := (hsq.mul_right K).neg
    refine Summable.of_norm_bounded this.norm fun t => ?_
    split_ifs <;> simp <;> positivity
  have hsi : Summable fun t => if t = n then (0 : ℝ) else (q t).toReal * f t := by
    refine Summable.of_norm_bounded hs.norm fun t => ?_
    split_ifs <;> simp <;> positivity
  have hle : ∑' t, (if t = n then (0 : ℝ) else -((q t).toReal * K)) ≤
      ∑' t, (if t = n then (0 : ℝ) else (q t).toReal * f t) := by
    refine hsK.tsum_le_tsum (fun t => ?_) hsi
    split_ifs
    · exact le_rfl
    · have := neg_abs_le (f t)
      have h0 := (ENNReal.toReal_nonneg (a := q t))
      nlinarith [hK t]
  have hval : ∑' t, (if t = n then (0 : ℝ) else -((q t).toReal * K)) = -((1 - (q n).toReal) * K) := by
    have hsm : Summable fun t => -((q t).toReal * K) := (hsq.mul_right K).neg
    have e := hsm.tsum_eq_add_tsum_ite n
    rw [tsum_neg, tsum_mul_right, pmf_tsum_toReal] at e
    linarith
  rw [hval] at hle
  linarith
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem abs_lval_le (l : PMF A) : |lval E l| ≤ UB E := by
  have h := abs_v_le E (l := fun a => (l a).toReal) (fun a => ENNReal.toReal_nonneg)
    (sum_toReal_pmf l)
  exact h
theorem abs_sum_max_le {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) {v : ℝ} (hv : |v| ≤ UB E) :
    |∑ θ, b θ * max (E.uState θ) v| ≤ UB E := by
  calc |∑ θ, b θ * max (E.uState θ) v| ≤ ∑ θ, |b θ * max (E.uState θ) v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ θ, b θ * UB E := Finset.sum_le_sum fun θ _ => by
        rw [abs_mul, abs_of_nonneg (hb.1 θ)]
        refine mul_le_mul_of_nonneg_left ?_ (hb.1 θ)
        have h1 := abs_uState_le' E θ
        rw [abs_le] at h1 hv ⊢
        constructor
        · exact le_trans h1.1 (le_max_left _ _)
        · exact max_le h1.2 hv.2
    _ = UB E := by rw [← Finset.sum_mul, hb.2, one_mul]
theorem abs_typeBound_le (d : DData Θ A) (x : Experiment Θ × ℕ) (hL : |d.vL x| ≤ UB E)
    (hH : |d.vH x| ≤ UB E) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) (t : ℕ) :
    |typeBound d E x t b| ≤ UB E := by
  classical
  unfold typeBound
  have hLH : |max (d.vL x) (d.vH x)| ≤ UB E := by
    rw [abs_le] at hL hH ⊢
    exact ⟨le_trans hL.1 (le_max_left _ _), max_le hL.2 hH.2⟩
  split_ifs
  · exact hL
  · exact Gg_abs (abs_lpVal_le E hH hb) (abs_lpVal_le E hL hb) hH _ _
  · refine Gg_abs (C := UB E) ?_ ?_ hH _ _
    · first | exact abs_sum_max_le E hb hLH | exact abs_sum_max_le E hb hL
    · first | exact abs_sum_max_le E hb hL | exact abs_sum_max_le E hb hLH
theorem recVal_ge (r : HeadData Θ A) (x : Experiment Θ × ℕ) {b : Θ → ℝ}
    (hb : b ∈ stdSimplex ℝ Θ) (hH : |r.vH| ≤ UB E) (n : ℕ) :
    (p n).toReal * typeBound (dLoc E p x r) E x n b - (1 - (p n).toReal) * UB E ≤
      recVal E p r x b :=
  tsum_ge_single p n (abs_typeBound_le E (dLoc E p x r) x (abs_lval_le E r.l) hH hb)
theorem typeBound_m_ge (d : DData Θ A) (x : Experiment Θ × ℕ) (hm : 1 ≤ d.m x)
    (hnt : ¬ IsTop d (d.m x)) (b : Θ → ℝ) :
    d.vH x ≤ typeBound d E x (d.m x) b := by
  classical
  unfold typeBound
  rw [if_neg (by omega), if_neg hnt]
  unfold Gn Gg
  have hl : ([x] : Hist Θ).length = 1 := rfl
  have hn : nU ([x] : Hist Θ) = 0 := by
    unfold nU; simp
  rw [hl, hn, if_neg (by omega), if_pos ⟨hm, by omega⟩]
  exact le_max_left _ _
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem pebe_genE {W : (Θ → ℝ) → ℝ} (hW : UpperSemicontinuousOn W (stdSimplex ℝ Θ)) {C : ℝ}
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |W μ| ≤ C)
    (Roff : Experiment Θ × ℕ → HeadData Θ A)
    (hRoff : ∀ x, LocOK E p x (Roff x) ∧ DomLoc E p x (Roff x))
    (hoffV : ∀ σ s, probOut E.π0 σ s ≠ 0 →
      recVal E p (Roff (σ, s)) (σ, s) (postOf E.π0 σ s) ≤ W (postOf E.π0 σ s))
    (hon : ∀ x, (St [x]).Nonempty → ∃ r, LocOK E p x r ∧ DomLoc E p x r ∧
      W (naiveBelief E [x]) ≤ recVal E p r x (naiveBelief E [x])) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ Cv W E.π0 ≤ senderPayoff E p σs α := by
  classical
  let Ron : (Θ → ℝ) → Experiment Θ × ℕ → HeadData Θ A := fun b x =>
    if h : ∃ r, LocOK E p x r ∧ DomLoc E p x r ∧ W b ≤ recVal E p r x b then Classical.choose h
    else Roff x
  refine pebe_gen E p hW hC Roff hRoff hoffV Ron fun x hS => ?_
  have h := hon x hS
  have e : Ron (naiveBelief E [x]) x = Classical.choose h := by
    simp only [Ron]; rw [dif_pos h]
  rw [e]; exact Classical.choose_spec h
theorem usc_max {f g : (Θ → ℝ) → ℝ} {s : Set (Θ → ℝ)} (hf : UpperSemicontinuousOn f s)
    (hg : UpperSemicontinuousOn g s) : UpperSemicontinuousOn (fun b => max (f b) (g b)) s := by
  intro b hb y hy
  have h1 := hf b hb y (lt_of_le_of_lt (le_max_left _ _) hy)
  have h2 := hg b hb y (lt_of_le_of_lt (le_max_right _ _) hy)
  filter_upwards [h1, h2] with z hz1 hz2
  exact max_lt hz1 hz2
theorem recVal_phi0 {r : HeadData Θ A} (hm : r.m = 0) (x : Experiment Θ × ℕ)
    (hopt : LP.lpObj E (lval E r.l) r.J0 = LP.lpVal E (lval E r.l) (naiveBelief E [x])) :
    recVal E p r x (naiveBelief E [x]) = Phi0 E (p 0).toReal (RmE p (NtopOf p)) (RtE p (NtopOf p))
      (naiveBelief E [x], qOf r) := by
  rw [recVal_m0 E p hm]
  unfold Phi0
  rw [val_qOf]
  show _ = _ + _ + RtE p (NtopOf p) * LP.lpObj E (lval E r.l) r.J0
  rw [hopt]
theorem recVal_recU (hp0 : p 0 = 0) {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) :
    recVal E p (recU E x) x (naiveBelief E [x]) =
      W00 E (RmE p (NtopOf p)) (RtE p (NtopOf p)) (naiveBelief E [x]) := by
  rw [recVal_m0 E p rfl, lval_recU, ← mU_naive E hS, hp0]
  have e3 : ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (mU E (naiveBelief E [x])) =
      ∑ θ, naiveBelief E [x] θ * E.uState θ := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : naiveBelief E [x] θ = 0
    · rw [h, zero_mul, zero_mul]
    · rw [max_eq_left (mU_le E h)]
  rw [e3]
  unfold W00
  simp
open Classical in
noncomputable def Wb : (Θ → ℝ) → ℝ :=
  if p 0 = 0 then W00 E (RmE p (NtopOf p)) (RtE p (NtopOf p)) else W0p E p
theorem Wb_usc : UpperSemicontinuousOn (Wb E p) (stdSimplex ℝ Θ) := by
  unfold Wb
  split_ifs with hp0
  · exact W00_usc E (RmE_nonneg p _) (RtE_nonneg p _)
  · exact W0_usc E (ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)) (RmE_nonneg p _)
      (RtE_nonneg p _)
theorem abs_Wb_le {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) : |Wb E p b| ≤ UB E := by
  have hsum := mass_sum p (NtopOf p)
  unfold Wb
  split_ifs with hp0
  · refine abs_W00_le E (RmE_nonneg p _) (RtE_nonneg p _) ?_ hb
    linarith [ENNReal.toReal_nonneg (a := p 0)]
  · exact abs_W0_le E (ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)) (RmE_nonneg p _)
      (RtE_nonneg p _) hsum hb
open Classical in
noncomputable def baseOff (x : Experiment Θ × ℕ) : HeadData Θ A :=
  if p 0 = 0 then recU E x else rec0 E p (NtopOf p) x
open Classical in
noncomputable def baseOn (x : Experiment Θ × ℕ) : HeadData Θ A :=
  if p 0 = 0 then recU E x
  else if ¬ Revealed [x] ∧ (St [x]).Nonempty then recQ E (qstar E p (naiveBelief E [x])) x
  else rec0 E p (NtopOf p) x
theorem baseOff_ok (x : Experiment Θ × ℕ) :
    LocOK E p x (baseOff E p x) ∧ DomLoc E p x (baseOff E p x) := by
  unfold baseOff
  split_ifs with hp0
  · exact ⟨locOK_recU E p hp0 x, domLoc_m0 E p rfl x⟩
  · exact ⟨locOK_rec0 E p (rec0OK_of_recOK E p hp0 (rec0_ok E p (NtopOf p) hp0 x)),
      domLoc_m0 E p (rec0_ok E p (NtopOf p) hp0 x).hm x⟩
theorem baseOn_ok (x : Experiment Θ × ℕ) :
    LocOK E p x (baseOn E p x) ∧ DomLoc E p x (baseOn E p x) := by
  unfold baseOn
  split_ifs with hp0 h
  · exact ⟨locOK_recU E p hp0 x, domLoc_m0 E p rfl x⟩
  · exact ⟨locOK_rec0 E p (rec0OK_of_recOK E p hp0 (recQ_ok E p hp0 h.1
      (qstar_spec E p hp0 (naiveBelief_simplex' E h.2)).1)), domLoc_m0 E p rfl x⟩
  · exact ⟨locOK_rec0 E p (rec0OK_of_recOK E p hp0 (rec0_ok E p (NtopOf p) hp0 x)),
      domLoc_m0 E p (rec0_ok E p (NtopOf p) hp0 x).hm x⟩
theorem baseOff_val {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) :
    recVal E p (baseOff E p x) x (naiveBelief E [x]) ≤ Wb E p (naiveBelief E [x]) := by
  unfold baseOff Wb
  split_ifs with hp0
  · rw [recVal_recU E p hp0 hS]
  · have hR := rec0_ok E p (NtopOf p) hp0 x
    rw [recVal_phi0 E p hR.hm x (hR.hJ hS).2]
    exact le_csSup (bddAbove_W0 E _ _ _ _) ⟨_, rec_mem_graph E p hp0 hR hS, rfl⟩
theorem baseOn_val {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) :
    Wb E p (naiveBelief E [x]) ≤ recVal E p (baseOn E p x) x (naiveBelief E [x]) := by
  unfold baseOn Wb
  split_ifs with hp0 h
  · rw [recVal_recU E p hp0 hS]
  · have hq := qstar_spec E p hp0 (naiveBelief_simplex' E hS)
    have hR := recQ_ok E p hp0 h.1 hq.1
    rw [recVal_phi0 E p hR.hm x (hR.hJ hS).2, qOf_recQ E hq.1.2.1.1 hq.1.2.1.2.1, hq.2]
  · have hr : Revealed [x] := by
      by_contra hr; exact h ⟨hr, hS⟩
    obtain ⟨θ, hθ⟩ := hr
    have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
    have hR := rec0_ok E p (NtopOf p) hp0 x
    rw [recVal_phi0 E p hR.hm x (hR.hJ hS).2]
    refine le_trans ?_ (Phi0_rec0_rev E p hp0 hθ)
    rw [naiveBelief_single_of' E hθ]
    exact W0_le_of E hp0' (RmE_nonneg p _) (RtE_nonneg p _) (single_mem_stdSimplex ℝ θ)
      fun q hq => Phi0_single_le E hp0' (RmE_nonneg p _) (RtE_nonneg p _) (mass_sum p _) hq
theorem pebe_max {W1 : (Θ → ℝ) → ℝ} (hW1 : UpperSemicontinuousOn W1 (stdSimplex ℝ Θ)) {C : ℝ}
    (hC1 : ∀ μ ∈ stdSimplex ℝ Θ, |W1 μ| ≤ C)
    (hgood : ∀ x, (St [x]).Nonempty → Wb E p (naiveBelief E [x]) < W1 (naiveBelief E [x]) →
      ∃ r, LocOK E p x r ∧ DomLoc E p x r ∧
        W1 (naiveBelief E [x]) ≤ recVal E p r x (naiveBelief E [x])) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ Cv (fun b => max (Wb E p b) (W1 b)) E.π0 ≤ senderPayoff E p σs α := by
  refine pebe_genE E p (usc_max (Wb_usc E p) hW1) (C := max (UB E) C) (fun μ hμ => ?_)
    (baseOff E p) (baseOff_ok E p) (fun σ s hP => ?_) (fun x hS => ?_)
  · have h1 := abs_Wb_le E p hμ
    have h2 := hC1 μ hμ
    rw [abs_le] at h1 h2 ⊢
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans h1.1 (le_max_left _ _))
    · exact max_le (h1.2.trans (le_max_left _ _)) (h2.2.trans (le_max_right _ _))
  · rw [← naiveBelief_head E (σ, s)]
    exact (baseOff_val E p (St_head_ne E hP)).trans (le_max_left _ _)
  · by_cases hlt : Wb E p (naiveBelief E [x]) < W1 (naiveBelief E [x])
    · obtain ⟨r, h1, h2, h3⟩ := hgood x hS hlt
      exact ⟨r, h1, h2, by rw [max_eq_right hlt.le]; exact h3⟩
    · push_neg at hlt
      exact ⟨baseOn E p x, (baseOn_ok E p x).1, (baseOn_ok E p x).2,
        by rw [max_eq_left hlt]; exact baseOn_val E p hS⟩
end Dsn
end SelectiveDisclosure
end
section
namespace SelectiveDisclosure
namespace Strict
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem continuous_recvPayoff (E : Environment Θ A) (a : A) :
    Continuous fun π : Θ → ℝ => E.recvPayoff π a := by
  unfold Environment.recvPayoff
  fun_prop
theorem astar_eq_singleton_nhds (E : Environment Θ A) (π : Θ → ℝ) (a : A)
    (h : E.Astar π = {a}) :
    ∃ r > 0, ∀ π' : Θ → ℝ, ‖π' - π‖ ≤ r → E.Astar π' = {a} := by
  classical
  have hstrict : ∀ a', a' ≠ a → E.recvPayoff π a' < E.recvPayoff π a := by
    intro a' ha'
    have ha : a ∈ E.Astar π := by rw [h]; rfl
    rcases (ha a').lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : a' ∈ E.Astar π := fun b => (ha b).trans_eq heq.symm
      rw [h] at this
      exact ha' this
  have hev : ∀ᶠ π' in nhds π, ∀ a', a' ≠ a → E.recvPayoff π' a' < E.recvPayoff π' a := by
    rw [Filter.eventually_all]
    intro a'
    by_cases ha' : a' = a
    · exact Filter.Eventually.of_forall fun _ h' => absurd ha' h'
    · have hc : Continuous fun π' : Θ → ℝ => E.recvPayoff π' a - E.recvPayoff π' a' :=
        (continuous_recvPayoff E a).sub (continuous_recvPayoff E a')
      have h0 : 0 < E.recvPayoff π a - E.recvPayoff π a' := sub_pos.2 (hstrict a' ha')
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0)] with π' hπ' _
      linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun π' hπ' => ?_⟩
  have hd : dist π' π < ε := by rw [dist_eq_norm]; linarith
  have hs := hball hd
  ext a'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ha'
    by_contra hne
    exact absurd (ha' a) (not_le.2 (hs a' hne))
  · rintro rfl b
    by_cases hb : b = a'
    · rw [hb]
    · exact (hs b hb).le
end Strict
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem uBar_eq_of_single {E : Environment Θ A} {π : Θ → ℝ} {a : A} (h : E.Astar π = {a}) :
    E.uBar π = E.us a := by
  unfold Environment.uBar; rw [h, Set.image_singleton, csSup_singleton]
theorem near_norm {g β : Θ → ℝ} (hg : g ∈ stdSimplex ℝ Θ) {D : ℝ}
    (hD : ∑ θ, |β θ - g θ| ≤ D) (hD2 : D ≤ 1 / 2) :
    0 < ∑ θ, β θ ∧ ∀ θ, |β θ / ∑ θ', β θ' - g θ| ≤ 4 * D := by
  set S := ∑ θ, β θ
  have hS1 : |S - 1| ≤ D := by
    have : S - 1 = ∑ θ, (β θ - g θ) := by rw [Finset.sum_sub_distrib, hg.2]
    rw [this]; exact (Finset.abs_sum_le_sum_abs _ _).trans hD
  have hSpos : 1 / 2 ≤ S := by rw [abs_le] at hS1; linarith
  refine ⟨by linarith, fun θ => ?_⟩
  have hgθ : g θ ≤ 1 := (Finset.single_le_sum (fun θ' _ => hg.1 θ') (Finset.mem_univ θ)).trans_eq hg.2
  have hθ : |β θ - g θ| ≤ D :=
    (Finset.single_le_sum (f := fun θ => |β θ - g θ|) (fun θ' _ => abs_nonneg _)
      (Finset.mem_univ θ)).trans hD
  have hS0 : 0 < S := by linarith
  have e : β θ / S - g θ = ((β θ - g θ) + g θ * (1 - S)) / S := by field_simp; ring
  rw [e, abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
  have h1 : |(β θ - g θ) + g θ * (1 - S)| ≤ 2 * D := by
    have h2 : |g θ * (1 - S)| ≤ D := by
      rw [abs_mul, abs_of_nonneg (hg.1 θ), abs_sub_comm]
      calc g θ * |S - 1| ≤ 1 * D := mul_le_mul hgθ hS1 (abs_nonneg _) zero_le_one
        _ = D := one_mul D
    calc _ ≤ |β θ - g θ| + |g θ * (1 - S)| := abs_add_le _ _
      _ ≤ 2 * D := by linarith
  have hD0 : 0 ≤ D := le_trans (Finset.sum_nonneg fun θ _ => abs_nonneg _) hD
  nlinarith
theorem astar_near [Nonempty A] (E : Environment Θ A) {g : Θ → ℝ} (hg : g ∈ stdSimplex ℝ Θ) {a : A}
    (hA : E.Astar g = {a}) :
    ∃ D > 0, D ≤ 1 / 2 ∧ ∀ β : Θ → ℝ, ∑ θ, |β θ - g θ| ≤ D →
      0 < ∑ θ, β θ ∧ E.Astar β = {a} := by
  obtain ⟨r, hr, hnb⟩ := Strict.astar_eq_singleton_nhds E g a hA
  refine ⟨min (1 / 2) (r / 4), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun β hβ => ?_⟩
  obtain ⟨hpos, hθ⟩ := near_norm hg hβ (min_le_left _ _)
  refine ⟨hpos, ?_⟩
  have hn : ‖(fun θ => β θ / ∑ θ', β θ') - g‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun θ => ?_
    rw [Real.norm_eq_abs]
    refine (hθ θ).trans ?_
    have := min_le_right (1 / 2 : ℝ) (r / 4)
    linarith
  have := hnb _ hn
  rwa [Astar_div E hpos β] at this
theorem numB_l1 {p0 pm pN : ℝ} (hp0 : 0 ≤ p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    (hsum : p0 + pm + pN = 1) {b c : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ)
    (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) {E : Environment Θ A} {J : Θ → Option A → ℝ}
    (hJ : J ∈ LP.jointSet E b) :
    ∑ θ, |numB p0 pm pN b c J θ - b θ| ≤ pm * ∑ θ, b θ * (1 - c θ) + 2 * pN := by
  have hJn : ∀ θ, J θ none ≤ b θ := by
    intro θ
    rw [← hJ.2.1 θ]
    exact Finset.single_le_sum (f := fun o => J θ o) (fun o _ => hJ.1 θ o) (Finset.mem_univ none)
  have hpt : ∀ θ, |numB p0 pm pN b c J θ - b θ| ≤
      pm * (b θ * (1 - c θ)) + (pN * b θ + pN * J θ none) := by
    intro θ
    unfold numB
    have h0 := hb.1 θ
    have h1 := hJ.1 θ none
    have hc1 := hc θ
    rw [abs_le]
    constructor
    · have : b θ * (p0 + pm * c θ) - b θ = -(pm * (b θ * (1 - c θ)) + pN * b θ) := by
        have : p0 = 1 - pm - pN := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg hpN h1]
    · have : b θ * (p0 + pm * c θ) - b θ = -(pm * (b θ * (1 - c θ)) + pN * b θ) := by
        have : p0 = 1 - pm - pN := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg hpm (mul_nonneg h0 (sub_nonneg.2 hc1.2)), mul_nonneg hpN h0,
        mul_nonneg hpN h1]
  calc ∑ θ, |numB p0 pm pN b c J θ - b θ|
      ≤ ∑ θ, (pm * (b θ * (1 - c θ)) + (pN * b θ + pN * J θ none)) := Finset.sum_le_sum fun θ _ => hpt θ
    _ = pm * ∑ θ, b θ * (1 - c θ) + (pN * ∑ θ, b θ + pN * ∑ θ, J θ none) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ pm * ∑ θ, b θ * (1 - c θ) + 2 * pN := by
        have : ∑ θ, J θ none ≤ 1 := (Finset.sum_le_sum fun θ _ => hJn θ).trans_eq hb.2
        rw [hb.2]; nlinarith
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
noncomputable def cle (v : ℝ) (θ : Θ) : ℝ := by
  classical
  exact if E.uState θ ≤ v then 1 else 0
noncomputable def recE (a : A) (x : Experiment Θ × ℕ) : HeadData Θ A :=
  { m := 0, l := PMF.pure a, vH := E.us a, cL := cle E (E.us a), wI := 0, th0 := thG E [x],
    J0 := optJ E (E.us a) (naiveBelief E [x]) }
theorem cle_mem (v : ℝ) (θ : Θ) : 0 ≤ cle E v θ ∧ cle E v θ ≤ 1 := by
  unfold cle; split_ifs <;> norm_num
theorem recE_ok {a : A} {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty)
    (hA : E.Astar (naiveBelief E [x]) = {a}) {D : ℝ}
    (hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - naiveBelief E [x] θ| ≤ D → 0 < ∑ θ, β θ ∧ E.Astar β = {a})
    (hsmall : RmE p (NtopOf p) * ∑ θ, naiveBelief E [x] θ * (1 - cle E (E.us a) θ) +
      2 * RtE p (NtopOf p) ≤ D) :
    Rec0OK E p (NtopOf p) x (recE E a x) := by
  classical
  have hb := naiveBelief_simplex' E hS
  have hl : lval E (recE E a x).l = E.us a := lval_pure E a
  have hJ := optJ_spec E (v := E.us a) hb.1
  refine ⟨rfl, fun θ => cle_mem E _ θ, fun θ h => ?_, fun θ h => ?_, hl.symm, rfl,
    fun θ hθ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · rw [hl] at h; show cle E _ θ = 1; unfold cle; rw [if_pos h.le]
  · rw [hl] at h; show cle E _ θ = 0; unfold cle; rw [if_neg (not_le.2 h)]
  · rw [naiveBelief_single_of' E hθ] at hA
    refine ⟨by rw [hl]; unfold Environment.uState; rw [uBar_eq_of_single hA], fun a' ha' => ?_⟩
    have : a' = a := by
      by_contra hne
      exact ha' (by show (PMF.pure a) a' = 0; rw [PMF.pure_apply, if_neg hne])
    rw [this, hA]; rfl
  · rw [hl]; exact hJ
  · have hN := hnear _ ((numB_l1 ENNReal.toReal_nonneg (RmE_nonneg p _) (RtE_nonneg p _)
      (mass_sum p _) hb (cle_mem E _) hJ.1).trans hsmall)
    refine ⟨hN.1, fun a' ha' => ?_⟩
    have : a' = a := by
      by_contra hne
      exact ha' (by show (PMF.pure a) a' = 0; rw [PMF.pure_apply, if_neg hne])
    rw [this]; show a ∈ E.Astar (numB _ _ _ _ (cle E (E.us a)) (optJ E (E.us a) _))
    rw [hN.2]; rfl
theorem recVal_recE (a : A) (x : Experiment Θ × ℕ) (hS : (St [x]).Nonempty) :
    E.us a - 2 * RtE p (NtopOf p) * UB E ≤ recVal E p (recE E a x) x (naiveBelief E [x]) := by
  have hb := naiveBelief_simplex' E hS
  rw [recVal_m0 E p rfl]
  have hl : lval E (recE E a x).l = E.us a := lval_pure E a
  rw [hl]
  have hv := abs_us_le E a
  have hlp := abs_lpVal_le E hv hb
  have hmax : E.us a ≤ ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (E.us a) := by
    calc E.us a = ∑ θ, naiveBelief E [x] θ * E.us a := by rw [← Finset.sum_mul, hb.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hb.1 θ)
  have hsum := mass_sum p (NtopOf p)
  have h0 := (ENNReal.toReal_nonneg (a := p 0))
  have hm := RmE_nonneg p (NtopOf p)
  have ht := RtE_nonneg p (NtopOf p)
  rw [abs_le] at hv hlp
  nlinarith [mul_le_mul_of_nonneg_left hmax hm, mul_le_mul_of_nonneg_left hlp.1 ht]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
include E in
theorem mixRU_rev {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    mixRU (Θ := Θ) w (some revE) = ENNReal.ofReal w := by
  classical
  unfold mixRU
  rw [PMF.map_apply, tsum_eq_single 1]
  · rw [if_pos (by simp), bern_one h0 h1]
  · intro o ho
    rw [if_neg]
    intro he
    rw [if_neg ho] at he
    exact unifE_ne_revE E (Option.some.inj he).symm
include E in
theorem mixRU_unif {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    mixRU (Θ := Θ) w (some unifE) = ENNReal.ofReal (1 - w) := by
  classical
  unfold mixRU
  rw [PMF.map_apply, tsum_eq_single 2]
  · rw [if_pos (by simp), bern_two h0 h1]
  · intro o ho
    by_cases h1o : o = 1
    · rw [if_pos h1o, if_neg]
      intro he
      exact unifE_ne_revE E (Option.some.inj he)
    · rw [bern_other h1o ho]; simp
section Head
variable {d E} {x : Experiment Θ × ℕ}
theorem nextD_low (hnr : ¬ Revealed [x]) {t : ℕ} (ht1 : 1 ≤ t) (htm : t < d.m x)
    (hnt : ¬ IsTop d t) : nextD E d t [x] = PMF.pure (some revE) := by
  have hneed := need_single d x
  have hl : ([x] : Hist Θ).length = 1 := rfl
  unfold nextD
  rw [if_neg (by rw [hl]; omega), if_neg (fun h' => hnt h'.1), if_neg hnr, if_neg hnt,
    if_neg (by rw [hneed]; omega), if_neg (by rw [hneed, hl]; omega),
    if_neg (by rw [hneed, hl]; omega)]
theorem nextD_mid (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (hnt : ¬ IsTop d (d.m x)) :
    nextD E d (d.m x) [x] = mixRU (d.wI x) := by
  have hneed := need_single d x
  have hl : ([x] : Hist Θ).length = 1 := rfl
  unfold nextD
  rw [if_neg (by rw [hl]; omega), if_neg (fun h' => hnt h'.1), if_neg hnr, if_neg hnt,
    if_neg (by rw [hneed]; omega), if_neg (by rw [hneed, hl]; omega),
    if_pos (by rw [hneed, hl]; omega), if_pos ⟨hl, rfl⟩]
  rfl
theorem nextD_high (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) {t : ℕ} (ht : d.m x < t) :
    nextD E d t [x] = PMF.pure (some unifE) := by
  have hneed := need_single d x
  have hl : ([x] : Hist Θ).length = 1 := rfl
  have hc : chainOut (ejAt E d) [x] = none := chainOut_single' _ x
  unfold nextD
  rw [if_neg (by rw [hl]; omega), if_neg (fun h' => h'.2 hc), if_neg hnr]
  by_cases htop : IsTop d t
  · rw [if_pos htop, if_neg (by rw [hneed]; omega), if_pos (by rw [hneed, hl]; omega)]
  · rw [if_neg htop, if_neg (by rw [hneed]; omega), if_pos (by rw [hneed, hl]; omega)]
open Classical in
theorem revW_cert (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (hnt : ¬ IsTop d (d.m x))
    (hw0 : 0 ≤ d.wI x) (hw1 : d.wI x ≤ 1) :
    revW d E p x = (∑' t, if t = 0 ∨ IsTop d t ∨ d.m x ≤ t then 0 else p t) +
      p (d.m x) * ENNReal.ofReal (d.wI x) := by
  unfold revW
  have hpt : ∀ t, (if t = 0 ∨ IsTop d t then 0 else p t * nextD E d t [x] (some revE)) =
      (if t = 0 ∨ IsTop d t ∨ d.m x ≤ t then 0 else p t) +
        (if t = d.m x then p (d.m x) * ENNReal.ofReal (d.wI x) else 0) := by
    intro t
    by_cases h0 : t = 0 ∨ IsTop d t
    · rw [if_pos h0, if_pos (by tauto), if_neg]; · simp
      rintro rfl; rcases h0 with h0 | h0
      · omega
      · exact hnt h0
    · rw [if_neg h0]
      push Not at h0
      rcases lt_trichotomy t (d.m x) with hlt | heq | hgt
      · rw [nextD_low hnr (by omega) hlt h0.2, PMF.pure_apply, if_pos rfl, mul_one,
          if_neg (by push Not; exact ⟨h0.1, h0.2, by omega⟩), if_neg (by omega), add_zero]
      · subst heq
        rw [nextD_mid hnr hm1 hnt, mixRU_rev E hw0 hw1, if_pos (Or.inr (Or.inr le_rfl)), zero_add,
          if_pos rfl]
      · rw [nextD_high hnr hm1 hgt, PMF.pure_apply, if_neg (fun he => unifE_ne_revE E
          (Option.some.inj he).symm), mul_zero, if_pos (Or.inr (Or.inr hgt.le)), if_neg (by omega),
          add_zero]
  rw [tsum_congr hpt, ENNReal.tsum_add, tsum_ite_eq]
theorem topW_cert (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x)
    (hN : ∀ N, d.Ntop = some N → d.m x < N) : topW d E p x = 0 := by
  unfold topW
  refine ENNReal.tsum_eq_zero.2 fun t => ?_
  split_ifs with h
  · rfl
  · push Not at h
    rw [nextD_high hnr hm1 (hN t h.2), PMF.pure_apply, if_neg, mul_zero]
    intro he
    exact ejE_ne_unifE E _ _ (Option.some.inj he)
open Classical in
theorem hiW_cert (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) :
    hiW d E p x = ∑' t, if t ≤ d.m x ∨ IsTop d t then 0 else p t := by
  unfold hiW
  refine tsum_congr fun t => ?_
  split_ifs with h
  · rfl
  · push Not at h
    rw [nextD_high hnr hm1 h.1, PMF.pure_apply, if_pos rfl, mul_one]
open Classical in
theorem tpW_cert (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) :
    tpW d E p x = ∑' t, if t ≤ d.m x ∨ ¬ IsTop d t then 0 else p t := by
  unfold tpW
  refine tsum_congr fun t => ?_
  split_ifs with h
  · rfl
  · push Not at h
    rw [nextD_high hnr hm1 h.1, PMF.pure_apply, if_pos rfl, mul_one]
theorem nextD_mid_unif (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) (hnt : ¬ IsTop d (d.m x))
    (hw0 : 0 ≤ d.wI x) (hw1 : d.wI x ≤ 1) :
    nextD E d (d.m x) [x] (some unifE) = ENNReal.ofReal (1 - d.wI x) := by
  rw [nextD_mid hnr hm1 hnt, mixRU_unif E hw0 hw1]
end Head
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable (d : DData Θ A) (E : Environment Θ A) [Nonempty A] (p : PMF ℕ)
theorem hempty_cert (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hm1 : 1 ≤ d.m x) (hN : ∀ N, d.Ntop = some N → d.m x < N)
    (hp0 : p 0 = 0) (hc0 : ∀ θ ∈ St [x], d.cL x θ = 0) :
    ∀ P ∈ recvInfo p [x], devs (GD E d) P ≠ prefDevs (GD E d) 0 [x] := by
  intro P hP hdev
  have hF := hP.1
  have hF0 : Feas0 p P.t P.hs P.D := ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.2⟩
  have hpos : ∀ y ∈ P.hs, y.1 P.θ y.2 ≠ 0 := hF.2.2.2.1
  have hdev' : devsQ (sigD E d) P.t P.hs P.D = prefDevs (sigD E d) P.t [x] := by
    rw [prefDevs_single]; exact hdev
  rcases classify_headD d E H hnr hF0 hP.2 hdev' hpos with ⟨h1, -, -⟩ | ⟨h1, h1', h2, h3⟩ |
    ⟨h1, h1', h2, h3⟩
  · exact hF.1 (h1 ▸ hp0)
  · have hθ : P.θ ∈ St [x] := mem_St.2 fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      exact hpos _ (by rw [h2]; simp)
    have hd := hdev'
    rw [h2, h3] at hd
    have := (expDevs_of_head d E hd).2.2
    unfold discDevs at this
    have hz : (sigD E d).disclose P.t [x, (revE, code P.θ)] ∅ = 0 := by
      show discD E d P.t [x, (revE, code P.θ)] ∅ = 0
      rw [discD_rev d E h1', decode_code, hc0 _ hθ]
      rw [mixD_empty le_rfl zero_le_one, ENNReal.ofReal_zero]
    rw [if_pos hz] at this
    simp at this
  · have hd := hdev'
    rw [h2, h3] at hd
    unfold cHD at hd
    have he : expDevs (sigD E d) P.t [x] ((ejAt E d [x], ocode Θ (none : Option A)) ::
        List.replicate (P.t - 1) unifP) = [] := (expDevs_of_head d E hd).1
    rw [expDevs, List.append_eq_nil_iff] at he
    have hne : (sigD E d).next P.t [x] (some (ejAt E d [x])) ≠ 0 := by
      intro h0
      have := he.1
      rw [if_pos h0] at this
      simp at this
    apply hne
    show nextD E d P.t [x] (some (ejAt E d [x])) = 0
    rw [nextD_high hnr hm1 (hN P.t h1'), PMF.pure_apply, if_neg]
    intro h
    exact ejE_ne_unifE E _ _ (Option.some.inj h)
theorem hiW_le_one (x : Experiment Θ × ℕ) : hiW d E p x ≤ 1 := by
  rw [← PMF.tsum_coe p]
  refine ENNReal.tsum_le_tsum fun t => ?_
  split_ifs
  · exact bot_le
  · exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
theorem tpW_le_one (x : Experiment Θ × ℕ) : tpW d E p x ≤ 1 := by
  rw [← PMF.tsum_coe p]
  refine ENNReal.tsum_le_tsum fun t => ?_
  split_ifs
  · exact bot_le
  · exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
noncomputable def cH (x : Experiment Θ × ℕ) (θ : Θ) : ℝ := by
  classical
  exact if E.uState θ ≤ d.vH x then 1 else 0
theorem cH_mem (x : Experiment Θ × ℕ) (θ : Θ) : 0 ≤ cH d E x θ ∧ cH d E x θ ≤ 1 := by
  unfold cH; split_ifs <;> norm_num
noncomputable def P0m (x : Experiment Θ × ℕ) : ℝ :=
  (p (d.m x) * nextD E d (d.m x) [x] (some unifE)).toReal
theorem naiveBelief_hmD (x : Experiment Θ × ℕ) : naiveBelief E (hmD d x) = naiveBelief E [x] := by
  unfold hmD; exact naiveBelief_unifs E [x] (d.m x)
theorem WMD_toReal {x : Experiment Θ × ℕ}
    (hJ : d.Jf (hmD d x) ∈ LP.jointSet E (naiveBelief E [x]))
    (hZ : 0 < ∑ θ, naiveLik E [x] θ) (θ : Θ) :
    (E.prior θ * WMD d E p x θ).toReal = (∑ θ, naiveLik E [x] θ) *
      numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal (naiveBelief E [x])
        (cH d E x) (d.Jf (hmD d x)) θ := by
  classical
  set Z := ∑ θ, naiveLik E [x] θ
  have hnl : (E.prior θ).toReal * (lik θ [x]).toReal = naiveLik E [x] θ := by
    rw [lik_toReal]; rfl
  have hpm : hiW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hiW_le_one d E p x)
  have htm : tpW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tpW_le_one d E p x)
  have hej : ejAt E d (hmD d x) θ (ocode Θ (none : Option A)) ≠ ⊤ := PMF.apply_ne_top _ _
  have hP0 : p (d.m x) * nextD E d (d.m x) [x] (some unifE) ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hind : ((if E.uState θ ≤ d.vH x then 1 else 0 : ENNReal)).toReal = cH d E x θ := by
    unfold cH; split_ifs <;> simp
  have hind' : (if E.uState θ ≤ d.vH x then 1 else 0 : ENNReal) ≠ ⊤ := by
    split_ifs <;> simp
  unfold WMD
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul, hnl,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hP0, ENNReal.mul_ne_top hpm hind'⟩)
      (ENNReal.mul_ne_top htm hej),
    ENNReal.toReal_add hP0 (ENNReal.mul_ne_top hpm hind'),
    ENNReal.toReal_mul (a := hiW d E p x), ENNReal.toReal_mul (a := tpW d E p x), hind]
  have hnn : 0 ≤ naiveLik E [x] θ := by
    unfold naiveLik
    exact mul_nonneg ((Infra.prior_simplex E).1 θ) (List.prod_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg)
  have hejd : ejAt E d (hmD d x) = ejE (d.Jf (hmD d x)) (naiveBelief E [x]) := by
    show ejE (d.Jf (hmD d x)) (naiveBelief E (hmD d x)) = _
    rw [naiveBelief_hmD]
  rcases hnn.lt_or_eq with hpos | hzero
  · have hb : 0 < naiveBelief E [x] θ := div_pos hpos hZ
    rw [hejd, show ejE (d.Jf (hmD d x)) (naiveBelief E [x]) θ (ocode Θ (none : Option A)) = _ from
      ejE_apply_ocode hb (hJ.1 θ) (hJ.2.1 θ) none,
      ENNReal.toReal_ofReal (div_nonneg (hJ.1 θ none) hb.le)]
    unfold numB P0m
    have hnb : naiveBelief E [x] θ = naiveLik E [x] θ / Z := rfl
    rw [hnb] at hb ⊢
    field_simp
  · have hb : naiveBelief E [x] θ = 0 := by
      show naiveLik E [x] θ / Z = 0; rw [← hzero, zero_div]
    have hJn : d.Jf (hmD d x) θ none = 0 :=
      le_antisymm (hb ▸ LP.jointSet_bound E hJ θ none) (hJ.1 θ none)
    unfold numB
    rw [← hzero, hb, hJn]; ring
theorem recvBelief_hmD_real (H : DomHyp E p d) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x])
    (hC : CertHyp E d x)
    (hJ : d.Jf (hmD d x) ∈ LP.jointSet E (naiveBelief E [x])) (hZ : 0 < ∑ θ, naiveLik E [x] θ)
    (hpos : 0 < ∑ θ, numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal
      (naiveBelief E [x]) (cH d E x) (d.Jf (hmD d x)) θ) (θ : Θ) :
    recvBelief (νD E p d) p (hmD d x) θ =
      numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal (naiveBelief E [x]) (cH d E x)
        (d.Jf (hmD d x)) θ / ∑ θ', numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal
          (naiveBelief E [x]) (cH d E x) (d.Jf (hmD d x)) θ' := by
  have hfin : ∀ θ, E.prior θ * WMD d E p x θ ≠ ⊤ := by
    intro θ
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (lik_ne_top θ _) ?_)
    have hpm : hiW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hiW_le_one d E p x)
    have htm : tpW d E p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tpW_le_one d E p x)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _), ENNReal.mul_ne_top hpm ?_⟩,
      ENNReal.mul_ne_top htm (PMF.apply_ne_top _ _)⟩
    split_ifs <;> simp
  have hsum : (∑ θ, E.prior θ * WMD d E p x θ).toReal = (∑ θ, naiveLik E [x] θ) *
      ∑ θ, numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal (naiveBelief E [x])
        (cH d E x) (d.Jf (hmD d x)) θ := by
    rw [ENNReal.toReal_sum (fun θ _ => hfin θ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => WMD_toReal d E p hJ hZ θ
  have hW : ∑ θ, E.prior θ * WMD d E p x θ ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hsum
    exact (mul_pos hZ hpos).ne' hsum.symm
  rw [recvBelief_hmD d E p H hnr hC hW θ, ENNReal.toReal_div, hsum,
    WMD_toReal d E p hJ hZ θ, mul_div_mul_left _ _ hZ.ne']
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
open Classical in
noncomputable def vJc (n : ℕ) (vH vL : ℝ) : ℝ :=
  if 1 ≤ n ∧ ∃ N, NtopOf p = some N ∧ n ≤ 0 + (N - 1) then vH else vL
noncomputable def recC (n : ℕ) (a : A) (l : PMF A) (c : Θ → ℝ) (w : ℝ) (x : Experiment Θ × ℕ) :
    HeadData Θ A :=
  { m := n, l := l, vH := E.us a, cL := c, wI := w, th0 := thG E [x],
    J0 := optJ E (vJc p n (E.us a) (lval E l)) (naiveBelief E [x]) }
variable {E p} {σ0 : Experiment Θ} {H : Experiment Θ × ℕ → HeadData Θ A}
theorem Jf_nonhead {h : Hist Θ} (hl : h.length ≠ 1) :
    (mkD E σ0 (NtopOf p) H).Jf h = optJ E (vJ (mkD E σ0 (NtopOf p) H) h) (naiveBelief E h) := by
  show (if h.length = 1 then _ else _) = _
  rw [if_neg hl]; rfl
theorem vJ_head_recC {n : ℕ} {a : A} {l : PMF A} {c : Θ → ℝ} {w : ℝ} {x : Experiment Θ × ℕ}
    (hH : H x = recC E p n a l c w x) :
    vJ (mkD E σ0 (NtopOf p) H) [x] = vJc p n (E.us a) (lval E l) := by
  classical
  unfold vJ vJc
  have hm : (mkD E σ0 (NtopOf p) H).m (hd [x]) = n := by show (H x).m = n; rw [hH]; rfl
  have hvH : (mkD E σ0 (NtopOf p) H).vH (hd [x]) = E.us a := by show (H x).vH = _; rw [hH]; rfl
  have hvL : (mkD E σ0 (NtopOf p) H).vL (hd [x]) = lval E l := by
    show lval E (H x).l = _; rw [hH]; rfl
  have hN : (mkD E σ0 (NtopOf p) H).Ntop = NtopOf p := rfl
  rw [hm, hvH, hvL, hN, nU_single]
  simp only [List.length_singleton]
theorem headOK_cert {n : ℕ} {a : A} {l : PMF A} {c : Θ → ℝ} {w : ℝ} {x : Experiment Θ × ℕ}
    (hH : H x = recC E p n a l c w x) (hn1 : 1 ≤ n) (hnr : ¬ Revealed [x])
    (hS : (St [x]).Nonempty)
    (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) (hfp1 : ∀ θ, E.uState θ < lval E l → c θ = 1)
    (hfp0 : ∀ θ, lval E l < E.uState θ → c θ = 0)
    (hImit : ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E l) ≤ E.us a)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hw : w * (E.us a - ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E l)) = 0)
    (hHM : (recvInfo p (hmD (mkD E σ0 (NtopOf p) H) x)).Nonempty →
      E.uBar (recvBelief (νD E p (mkD E σ0 (NtopOf p) H)) p (hmD (mkD E σ0 (NtopOf p) H) x)) =
        E.us a)
    (hlx : (recvInfo p [x]).Nonempty → ∀ a', l a' ≠ 0 →
      a' ∈ E.Astar (recvBelief (νD E p (mkD E σ0 (NtopOf p) H)) p [x])) :
    HeadOK (mkD E σ0 (NtopOf p) H) E p x := by
  classical
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = n := by show (H x).m = n; rw [hH]; rfl
  have hcL : d.cL x = c := by show (H x).cL = c; rw [hH]; rfl
  have hvL : d.vL x = lval E l := by show lval E (H x).l = _; rw [hH]; rfl
  have hvH : d.vH x = E.us a := by show (H x).vH = _; rw [hH]; rfl
  have hwI : d.wI x = w := by show (H x).wI = w; rw [hH]; rfl
  have hlx' : d.lx x = l := by show (H x).l = l; rw [hH]; rfl
  have himit : imitVal E d [x] = ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E l) := by
    unfold imitVal; rw [show hd [x] = x from rfl, hvL]
  have hb := naiveBelief_simplex' E hS
  have hvle : lval E l ≤ ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E l) := by
    calc lval E l = ∑ θ, naiveBelief E [x] θ * lval E l := by rw [← Finset.sum_mul, hb.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hb.1 θ)
  refine ⟨fun θ => by rw [hcL]; exact hc θ, fun θ h => by rw [hcL]; rw [hvL] at h; exact hfp1 θ h,
    fun θ h => by rw [hcL]; rw [hvL] at h; exact hfp0 θ h, fun _ => hnr,
    fun _ => by rw [himit, hvH]; exact hImit, fun _ => ?_, fun θ hθ => (hnr ⟨θ, hθ⟩).elim,
    by rw [hvL, hvH]; exact hvle.trans hImit, ⟨by rw [hwI]; exact hw0, by rw [hwI]; exact hw1,
      by rw [hwI, hvH, himit]; exact hw⟩, fun _ hne => by rw [hvH]; exact hHM hne,
    fun hne a' ha' => by rw [hlx'] at ha'; exact hlx hne a' ha'⟩
  have hJx : d.Jf [x] = (H x).J0 := by
    show (if ([x] : Hist Θ).length = 1 then (H (hd [x])).J0 else
      optJ E (vJ (mkD0 E σ0 (NtopOf p) H) [x]) (naiveBelief E [x])) = _
    rw [if_pos List.length_singleton]; rfl
  rw [hJx, vJ_head_recC hH, hH]
  exact optJ_spec E hb.1
theorem certHyp_cert {n : ℕ} {a : A} {l : PMF A} {c : Θ → ℝ} {w : ℝ} {x : Experiment Θ × ℕ}
    (hH : H x = recC E p n a l c w x) (hn1 : 1 ≤ n) (hnr : ¬ Revealed [x])
    (hS : (St [x]).Nonempty) (hA : E.Astar (naiveBelief E [x]) = {a})
    (hmin : E.uState (thG E [x]) ≤ E.us a) :
    CertHyp E (mkD E σ0 (NtopOf p) H) x := by
  classical
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = n := by show (H x).m = n; rw [hH]; rfl
  have hvH : d.vH x = E.us a := by show (H x).vH = _; rw [hH]; rfl
  refine ⟨by rw [hm]; exact hn1, fun j hj1 hjm => ?_, fun a' s hs hN hS' => ?_⟩
  · rw [hvH]
    have hl : ([x] ++ List.replicate j unifP).length = j + 1 := by simp
    have hhd : hd ([x] ++ List.replicate j unifP) = x := rfl
    unfold RtD
    rw [if_neg (by rw [hl]; omega), hhd, if_neg]
    · have hnr' : ¬ Revealed ([x] ++ List.replicate j unifP) := by
        unfold Revealed; rw [St_unifs]; exact hnr
      rw [if_neg hnr']
      split_ifs
      · rw [naiveBelief_unifs, uBar_eq_of_single hA]
      · rw [thG_unifs]; exact hmin
    · rintro ⟨-, ht⟩
      have := congrArg List.length ht
      simp at this
      omega
  · have hlen : (hmD d x).length ≠ 1 := by simp [hmD]; omega
    have hJ := Jf_nonhead (σ0 := σ0) (H := H) (p := p) (E := E) hlen
    have hvJ : vJ d (hmD d x) = d.vH x := by
      unfold vJ
      have hhd : hd (hmD d x) = x := by simpa using hd_hmD d x []
      rw [hhd, if_pos]
      obtain ⟨N, hN⟩ := hN
      refine ⟨by rw [hm]; exact hn1, N, hN, ?_⟩
      rw [nU_hmD]; omega
    have hS2 : (St (hmD d x)).Nonempty := by
      obtain ⟨θ, hθ⟩ := hS'
      exact ⟨θ, mem_St.2 fun z hz => mem_St.1 hθ z (List.mem_append_left _ hz)⟩
    have hopt := optJ_spec E (v := vJ d (hmD d x)) (naiveBelief_simplex' E hS2).1
    rw [← hJ] at hopt
    have := le_uBar_of_opt E hopt.1 hopt.2 a' (by rw [← hs]; exact hS')
    rw [hvJ] at this
    subst hs
    exact not_lt.2 this
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] {E : Environment Θ A} {p : PMF ℕ} {σ0 : Experiment Θ}
  {H : Experiment Θ × ℕ → HeadData Θ A}
theorem numB_div_near {P0 pm pN : ℝ} (hP0 : 0 < P0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN)
    {b c : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1)
    {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b) :
    ∑ θ, |numB P0 pm pN b c J θ / P0 - b θ| ≤ (pm + pN) / P0 := by
  have hJn : ∀ θ, J θ none ≤ b θ := by
    intro θ
    rw [← hJ.2.1 θ]
    exact Finset.single_le_sum (f := fun o => J θ o) (fun o _ => hJ.1 θ o) (Finset.mem_univ none)
  have e : ∀ θ, numB P0 pm pN b c J θ / P0 - b θ = (pm * (b θ * c θ) + pN * J θ none) / P0 := by
    intro θ; unfold numB; field_simp; ring
  have hnn : ∀ θ, 0 ≤ (pm * (b θ * c θ) + pN * J θ none) / P0 := fun θ =>
    div_nonneg (add_nonneg (mul_nonneg hpm (mul_nonneg (hb.1 θ) (hc θ).1))
      (mul_nonneg hpN (hJ.1 θ none))) hP0.le
  simp_rw [e, abs_of_nonneg (hnn _)]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hP0.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ θ, b θ * c θ ≤ 1 := (Finset.sum_le_sum fun θ _ =>
    mul_le_of_le_one_right (hb.1 θ) (hc θ).2).trans_eq hb.2
  have h2 : ∑ θ, J θ none ≤ 1 := (Finset.sum_le_sum fun θ _ => hJn θ).trans_eq hb.2
  nlinarith
theorem hHM_cert {n : ℕ} {a : A} {l : PMF A} {c : Θ → ℝ} {w : ℝ} {x : Experiment Θ × ℕ}
    (hH : H x = recC E p n a l c w x) (hDom : DomHyp E p (mkD E σ0 (NtopOf p) H))
    (hn1 : 1 ≤ n) (hnt : NtopOf p ≠ some n) (hnr : ¬ Revealed [x]) (hS : (St [x]).Nonempty)
    (hA : E.Astar (naiveBelief E [x]) = {a}) (hmin : E.uState (thG E [x]) ≤ E.us a)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {D : ℝ}
    (hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - naiveBelief E [x] θ| ≤ D → 0 < ∑ θ, β θ ∧ E.Astar β = {a})
    (hP : 0 < (p n).toReal * (1 - w))
    (hsmall : (hiW (mkD E σ0 (NtopOf p) H) E p x).toReal + (tpW (mkD E σ0 (NtopOf p) H) E p x).toReal
      ≤ D * ((p n).toReal * (1 - w))) :
    E.uBar (recvBelief (νD E p (mkD E σ0 (NtopOf p) H)) p (hmD (mkD E σ0 (NtopOf p) H) x)) =
      E.us a := by
  classical
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = n := by show (H x).m = n; rw [hH]; rfl
  have hwI : d.wI x = w := by show (H x).wI = w; rw [hH]; rfl
  have hnt' : ¬ IsTop d (d.m x) := by rw [hm]; exact hnt
  have hP0 : P0m d E p x = (p n).toReal * (1 - w) := by
    unfold P0m
    rw [nextD_mid_unif (E := E) hnr (by rw [hm]; exact hn1) hnt' (by rw [hwI]; exact hw0)
      (by rw [hwI]; exact hw1), hm, hwI, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  have hC := certHyp_cert (σ0 := σ0) hH hn1 hnr hS hA hmin
  have hb := naiveBelief_simplex' E hS
  have hlen : (hmD d x).length ≠ 1 := by simp [hmD]; omega
  have hJm : d.Jf (hmD d x) ∈ LP.jointSet E (naiveBelief E [x]) := by
    rw [Jf_nonhead hlen]
    have := (optJ_spec E (v := vJ d (hmD d x)) (naiveBelief_simplex' E
      (show (St (hmD d x)).Nonempty by unfold hmD; rw [St_unifs]; exact hS)).1).1
    rw [naiveBelief_hmD d E x] at this ⊢; exact this
  set β := numB (P0m d E p x) (hiW d E p x).toReal (tpW d E p x).toReal (naiveBelief E [x])
    (cH d E x) (d.Jf (hmD d x)) with hβ
  have hnear' := numB_div_near (E := E) (pm := (hiW d E p x).toReal) (pN := (tpW d E p x).toReal)
    (hP0 ▸ hP) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hb
    (cH_mem d E x) hJm
  have hD : ((hiW d E p x).toReal + (tpW d E p x).toReal) / P0m d E p x ≤ D := by
    rw [hP0, div_le_iff₀ hP]; exact hsmall
  obtain ⟨-, hAβ⟩ := hnear _ (hnear'.trans hD)
  have hpos : 0 < ∑ θ, β θ := by
    have : P0m d E p x ≤ ∑ θ, β θ := by
      calc P0m d E p x = ∑ θ, naiveBelief E [x] θ * P0m d E p x := by
            rw [← Finset.sum_mul, hb.2, one_mul]
        _ ≤ ∑ θ, β θ := Finset.sum_le_sum fun θ _ => by
            rw [hβ]; unfold numB
            have := mul_nonneg (ENNReal.toReal_nonneg (a := tpW d E p x)) (hJm.1 θ none)
            have := mul_nonneg (hb.1 θ) (mul_nonneg (ENNReal.toReal_nonneg (a := hiW d E p x))
              (cH_mem d E x θ).1)
            nlinarith
    rw [hP0] at this; linarith
  have hbel : recvBelief (νD E p d) p (hmD d x) = fun θ => β θ / ∑ θ', β θ' := by
    funext θ
    exact recvBelief_hmD_real d E p hDom hnr hC hJm (sum_naiveLik_pos E hS) hpos θ
  have hA' : E.Astar (fun θ => β θ / ∑ θ', β θ') = {a} := by
    rw [Astar_div E hpos β, ← Astar_div E (hP0 ▸ hP) β]; exact hAβ
  rw [hbel]; exact uBar_eq_of_single hA'
theorem recVal_recC_ge {n : ℕ} {a : A} {l : PMF A} {c : Θ → ℝ} {w : ℝ} (x : Experiment Θ × ℕ)
    (hn1 : 1 ≤ n) (hnt : NtopOf p ≠ some n) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    (p n).toReal * E.us a - (1 - (p n).toReal) * UB E ≤
      recVal E p (recC E p n a l c w x) x b := by
  have h := recVal_ge E p (recC E p n a l c w x) x hb (abs_us_le E a) n
  have h2 := typeBound_m_ge E (dLoc E p x (recC E p n a l c w x)) x hn1 hnt b
  have h0 := (ENNReal.toReal_nonneg (a := p n))
  have : (p n).toReal * E.us a ≤ (p n).toReal * typeBound (dLoc E p x (recC E p n a l c w x)) E x n b :=
    mul_le_mul_of_nonneg_left h2 h0
  linarith
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem hiW_tpW_le (d : DData Θ A) {x : Experiment Θ × ℕ} (hnr : ¬ Revealed [x]) (hm1 : 1 ≤ d.m x) :
    (hiW d E p x).toReal + (tpW d E p x).toReal ≤ 1 - (p (d.m x)).toReal := by
  classical
  rw [hiW_cert p hnr hm1, tpW_cert p hnr hm1]
  have hle : (∑' t, if t ≤ d.m x ∨ IsTop d t then 0 else p t) +
      (∑' t, if t ≤ d.m x ∨ ¬ IsTop d t then 0 else p t) ≤
      ∑' t, if t = d.m x then 0 else p t := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun t => ?_
    by_cases h1 : t ≤ d.m x
    · rw [if_pos (Or.inl h1), if_pos (Or.inl h1), zero_add]; exact bot_le
    · rw [if_neg (by omega : ¬ t = d.m x)]
      by_cases h2 : IsTop d t
      · rw [if_pos (Or.inr h2), if_neg (by tauto), zero_add]
      · rw [if_neg (by tauto), if_pos (Or.inr h2), add_zero]
  have hrest : (∑' t, if t = d.m x then 0 else p t) = 1 - p (d.m x) := by
    have e := ENNReal.tsum_eq_add_tsum_ite (f := fun t => p t) (d.m x)
    rw [PMF.tsum_coe] at e
    rw [e, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]
    exact tsum_congr fun t => by split_ifs <;> rfl
  rw [hrest] at hle
  have hne1 : (∑' t, if t ≤ d.m x ∨ IsTop d t then 0 else p t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_self_add.trans hle).trans tsub_le_self)
  have hne2 : (∑' t, if t ≤ d.m x ∨ ¬ IsTop d t then 0 else p t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_self.trans hle).trans tsub_le_self)
  rw [← ENNReal.toReal_add hne1 hne2]
  calc _ ≤ (1 - p (d.m x)).toReal := ENNReal.toReal_mono (by simp) hle
    _ = 1 - (p (d.m x)).toReal := by
        rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
noncomputable def recCU (n : ℕ) (a : A) (x : Experiment Θ × ℕ) : HeadData Θ A :=
  recC E p n a (PMF.pure (bestU E (Pi.single (thG E [x]) 1))) (thr E (E.uState (thG E [x]))) 0 x
theorem lval_recCU (x : Experiment Θ × ℕ) :
    lval E (PMF.pure (bestU E (Pi.single (thG E [x]) 1))) = E.uState (thG E [x]) :=
  lval_recU x
theorem locOK_recCU {n : ℕ} {a : A} {x : Experiment Θ × ℕ} (hp0 : p 0 = 0) (hn1 : 1 ≤ n)
    (hpn : p n ≠ 0) (hnt : NtopOf p ≠ some n) (hN : ∀ N, NtopOf p = some N → n < N)
    (hnr : ¬ Revealed [x]) (hS : (St [x]).Nonempty) (hA : E.Astar (naiveBelief E [x]) = {a})
    (hmin : E.uState (thG E [x]) ≤ E.us a)
    (hfull : ∑ θ, naiveBelief E [x] θ * E.uState θ ≤ E.us a) {D : ℝ}
    (hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - naiveBelief E [x] θ| ≤ D → 0 < ∑ θ, β θ ∧ E.Astar β = {a})
    (hsmall : 1 - (p n).toReal ≤ D * (p n).toReal) :
    LocOK E p x (recCU E p n a x) := by
  classical
  intro σ0 H hH hDom
  set d := mkD E σ0 (NtopOf p) H
  have hlv := lval_recCU E x
  have hmin' : ∀ θ, naiveBelief E [x] θ ≠ 0 → E.uState (thG E [x]) ≤ E.uState θ :=
    fun θ h => thG_le E hS (mem_St_of_naiveBelief E h)
  have e3 : ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (E.uState (thG E [x])) =
      ∑ θ, naiveBelief E [x] θ * E.uState θ := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : naiveBelief E [x] θ = 0
    · rw [h, zero_mul, zero_mul]
    · rw [max_eq_left (hmin' θ h)]
  have hm : d.m x = n := by show (H x).m = n; rw [hH]; rfl
  have hpn' : 0 < (p n).toReal := ENNReal.toReal_pos hpn (PMF.apply_ne_top _ _)
  refine headOK_cert hH hn1 hnr hS (fun θ => ?_) (fun θ h => ?_) (fun θ h => ?_) ?_ le_rfl zero_le_one
    (zero_mul _) (fun _ => ?_) (fun hne a' ha' => ?_)
  · simp only [thr]; split_ifs <;> norm_num
  · simp only [thr]; rw [hlv] at h; rw [if_pos h]
  · simp only [thr]; rw [hlv] at h; rw [if_neg (not_lt.2 h.le)]
  · rw [hlv, e3]; exact hfull
  · refine hHM_cert hH hDom hn1 hnt hnr hS hA hmin le_rfl zero_le_one hnear
      (by rw [sub_zero, mul_one]; exact hpn') ?_
    have := hiW_tpW_le E p d hnr (by rw [hm]; exact hn1)
    rw [hm] at this
    rw [sub_zero, mul_one]; linarith
  · rw [PMF.pure_apply] at ha'
    have ha'' : a' = bestU E (Pi.single (thG E [x]) 1) := by
      by_contra h; exact ha' (if_neg h)
    subst ha''
    have hth0 : d.th0 x = thG E [x] := by show (H x).th0 = _; rw [hH]; rfl
    have hvL : d.vL x = E.uState (d.th0 x) := by
      rw [hth0]; show lval E (H x).l = _; rw [hH]; exact hlv
    have hcL : d.cL x = thr E (E.uState (thG E [x])) := by show (H x).cL = _; rw [hH]; rfl
    have hc0 : ∀ θ ∈ St [x], d.cL x θ = 0 := fun θ hθ => by
      rw [hcL]; simp only [thr]; rw [if_neg (not_lt.2 (thG_le E hS hθ))]
    have ht : ∃ t, 1 ≤ t ∧ p t ≠ 0 ∧ (d.m x = 0 ∨ t ≤ d.m x) :=
      ⟨n, hn1, hpn, Or.inr (by rw [hm])⟩
    have hbel := recvBelief_head_des d E p hS hth0 hvL
      (hempty_cert d E p hDom hnr (by rw [hm]; exact hn1) (fun N hN' => by rw [hm]; exact hN N hN')
        hp0 hc0) ht
    have : recvBelief (νD E p d) p [x] = Pi.single (thG E [x]) 1 := by
      funext θ; rw [hbel θ, hth0]; simp [Pi.single_apply]
    rw [this]; exact bestU_mem E _
theorem domLoc_recCU {n : ℕ} {a : A} {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty)
    (hfull : ∑ θ, naiveBelief E [x] θ * E.uState θ ≤ E.us a) :
    DomLoc E p x (recCU E p n a x) := by
  have hlv := lval_recCU E x
  have hb := naiveBelief_simplex' E hS
  have hmin' : ∀ θ, naiveBelief E [x] θ ≠ 0 → E.uState (thG E [x]) ≤ E.uState θ :=
    fun θ h => thG_le E hS (mem_St_of_naiveBelief E h)
  have e3 : ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (E.uState (thG E [x])) =
      ∑ θ, naiveBelief E [x] θ * E.uState θ := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : naiveBelief E [x] θ = 0
    · rw [h, zero_mul, zero_mul]
    · rw [max_eq_left (hmin' θ h)]
  have himit : imitVal E (dLoc E p x (recCU E p n a x)) [x] =
      ∑ θ, naiveBelief E [x] θ * E.uState θ := by
    unfold imitVal
    show ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E (PMF.pure _)) = _
    rw [hlv, e3]
  have hle : E.uState (thG E [x]) ≤ ∑ θ, naiveBelief E [x] θ * E.uState θ := by
    calc E.uState (thG E [x]) = ∑ θ, naiveBelief E [x] θ * E.uState (thG E [x]) := by
          rw [← Finset.sum_mul, hb.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => by
          by_cases h : naiveBelief E [x] θ = 0
          · rw [h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hmin' θ h) (hb.1 θ)
  refine ⟨fun _ => ?_, fun _ => by rw [himit]; exact hfull⟩
  show lval E (PMF.pure _) ≤ E.us a
  rw [hlv]; exact hle.trans hfull
end Dsn
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
theorem exists_prior_lb (E : Environment Θ A) : ∃ ℓ > 0, ℓ ≤ 1 ∧ ∀ θ, ℓ ≤ E.π0 θ := by
  obtain ⟨θ0, -⟩ := E.prior.support_nonempty
  obtain ⟨θm, -, hm⟩ := Finset.exists_min_image Finset.univ E.π0 ⟨θ0, Finset.mem_univ _⟩
  refine ⟨E.π0 θm, ENNReal.toReal_pos (E.prior_pos θm) (PMF.apply_ne_top _ _), ?_,
    fun θ => hm θ (Finset.mem_univ _)⟩
  have := (prior_simplex E)
  exact (Finset.single_le_sum (fun θ _ => this.1 θ) (Finset.mem_univ θm)).trans_eq this.2
end Infra
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
end Infra
end SelectiveDisclosure
end
section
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
namespace SelectiveDisclosure
namespace Marg
open Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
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
noncomputable def dl (θ : Θ) : Belief Θ :=
  ⟨Pi.single θ 1, fun θ' => by by_cases h : θ' = θ <;> simp [Pi.single_apply, h],
    by simp⟩
open Classical in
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
noncomputable def wst : ℝ := ((q.map b) πs).toReal
theorem wst_eq : wst q b πs = ∑ a, if b a = πs then (q a).toReal else 0 := by
  unfold wst
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : b a = πs
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
open Classical in
noncomputable def wt (m : Θ → ℝ) : A ⊕ Option Θ → ℝ
  | Sum.inl a => if b a = πs then 0 else (q a).toReal
  | Sum.inr none => wst q b πs * ∑ θ, m θ
  | Sum.inr (some θ) => wst q b πs * ((πs : Θ → ℝ) θ - m θ)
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
theorem margin (hA2 : E.IsUniqueOptimal σstar) {πs : Belief Θ} (hπ : Induces σstar πs)
    {θ1 : Θ} (hθ1 : 0 < (πs : Θ → ℝ) θ1) (hnc : E.uBar πs < E.uState θ1) :
    ∃ η > 0, ∃ r > 0, ∀ μ ∈ stdSimplex ℝ Θ, ‖μ - (πs : Θ → ℝ)‖ ≤ r →
      ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ μ θ) →
        poolVal E μ m ≤ E.uState θ1 - η ∧
        ((πs : Θ → ℝ) θ1 / 4 ≤ μ θ1 - m θ1 → poolVal E μ m ≤ E.uBar πs - η) := by
  set c := (πs : Θ → ℝ) θ1 / 4 with hcdef
  have hc0 : 0 < c := by positivity
  have hπs : (πs : Θ → ℝ) ∈ stdSimplex ℝ Θ := πs.2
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
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A)
theorem le_uBar_of_mem {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.us a ≤ E.uBar π :=
  le_csSup ((Set.finite_range E.us).subset (Set.image_subset_range _ _)).bddAbove ⟨a, ha, rfl⟩
theorem val_le_uBar {l : A → ℝ} (h0 : ∀ a, 0 ≤ l a) (h1 : ∑ a, l a = 1) {π : Θ → ℝ}
    (hl : ∀ a, l a ≠ 0 → a ∈ E.Astar π) : ∑ a, l a * E.us a ≤ E.uBar π := by
  calc ∑ a, l a * E.us a ≤ ∑ a, l a * E.uBar π := Finset.sum_le_sum fun a _ => by
        by_cases h : l a = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (le_uBar_of_mem E (hl a h)) (h0 a)
    _ = E.uBar π := by rw [← Finset.sum_mul, h1, one_mul]
noncomputable def poolM (b : Θ → ℝ) (p0 R : ℝ) (c : Θ → ℝ) (θ : Θ) : ℝ :=
  b θ * (p0 + R * c θ) / (p0 + R)
theorem pool_bounds {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) {p0 R : ℝ} (hp0 : 0 < p0) (hR : 0 ≤ R)
    {c : Θ → ℝ} (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) {v : ℝ} (hv : |v| ≤ UB E)
    (hfp1 : ∀ θ, E.uState θ < v → c θ = 1) (hfp0 : ∀ θ, v < E.uState θ → c θ = 0)
    (hvu : v ≤ E.uBar (poolM b p0 R c)) :
    (∀ θ, 0 ≤ poolM b p0 R c θ) ∧ (∀ θ, poolM b p0 R c θ ≤ b θ) ∧
      v ≤ Marg.poolVal E b (poolM b p0 R c) ∧
      ∑ θ, b θ * max (E.uState θ) v ≤
        Marg.poolVal E b (poolM b p0 R c) + p0 / (p0 + R) * (2 * UB E) ∧
      (∀ θ, v < E.uState θ → poolM b p0 R c θ = b θ * (p0 / (p0 + R))) := by
  set m := poolM b p0 R c with hm
  have hpR : 0 < p0 + R := by linarith
  have hm0 : ∀ θ, 0 ≤ m θ := fun θ =>
    div_nonneg (mul_nonneg (hb.1 θ) (by nlinarith [(hc θ).1])) hpR.le
  have hmb : ∀ θ, m θ ≤ b θ := fun θ => by
    simp only [hm, poolM]
    rw [div_le_iff₀ hpR]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hc θ).2]) (hb.1 θ)
  have hm1 : ∀ θ, c θ = 1 → m θ = b θ := fun θ h => by
    simp only [hm, poolM]; rw [h, mul_one, mul_div_assoc, div_self hpR.ne', mul_one]
  have hm0' : ∀ θ, v < E.uState θ → m θ = b θ * (p0 / (p0 + R)) := fun θ h => by
    simp only [hm, poolM]; rw [hfp0 θ h, mul_zero, add_zero, mul_div_assoc]
  have hS0 : 0 ≤ ∑ θ, m θ := Finset.sum_nonneg fun θ _ => hm0 θ
  have hbase : (∑ θ, m θ) * v ≤ (∑ θ, m θ) * E.uBar m := mul_le_mul_of_nonneg_left hvu hS0
  unfold Marg.poolVal
  refine ⟨hm0, hmb, ?_, ?_, hm0'⟩
  · have hterm : ∀ θ, (b θ - m θ) * v ≤ (b θ - m θ) * E.uState θ := by
      intro θ
      by_cases h1 : c θ = 1
      · rw [hm1 θ h1, sub_self, zero_mul, zero_mul]
      · have : v ≤ E.uState θ := by
          by_contra h; exact h1 (hfp1 θ (lt_of_not_ge h))
        exact mul_le_mul_of_nonneg_left this (by linarith [hmb θ])
    have hsum : ∑ θ, (b θ - m θ) * v ≤ ∑ θ, (b θ - m θ) * E.uState θ :=
      Finset.sum_le_sum fun θ _ => hterm θ
    have e : (∑ θ, m θ) * v + ∑ θ, (b θ - m θ) * v = v := by
      rw [← Finset.sum_mul, ← add_mul, ← Finset.sum_add_distrib]
      simp only [add_sub_cancel]
      rw [hb.2, one_mul]
    linarith
  · have hUB : 0 ≤ UB E := le_trans (abs_nonneg _) hv
    have hs : 0 ≤ p0 / (p0 + R) := div_nonneg hp0.le hpR.le
    have hterm : ∀ θ, b θ * max (E.uState θ) v ≤
        m θ * v + (b θ - m θ) * E.uState θ + b θ * (p0 / (p0 + R) * (2 * UB E)) := by
      intro θ
      have hbθ := hb.1 θ
      have hX : 0 ≤ b θ * (p0 / (p0 + R) * (2 * UB E)) := by positivity
      rcases le_or_gt (E.uState θ) v with hle | hlt
      · rw [max_eq_right hle]
        by_cases h1 : c θ = 1
        · rw [hm1 θ h1]; linarith
        · have : v ≤ E.uState θ := by
            by_contra h; exact h1 (hfp1 θ (lt_of_not_ge h))
          have he : E.uState θ = v := le_antisymm hle this
          rw [he]; linarith
      · rw [max_eq_left hlt.le, hm0' θ hlt]
        have hu := abs_uState_le' E θ
        rw [abs_le] at hu hv
        have : E.uState θ - v ≤ 2 * UB E := by linarith
        nlinarith [mul_nonneg hbθ hs]
    have hsum := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => hterm θ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hb.2, one_mul] at hsum
    linarith
noncomputable def imitV (b : Θ → ℝ) (v : ℝ) : ℝ := ∑ θ, b θ * max (E.uState θ) v
theorem fpC_exists (b : Θ → ℝ) (p0 R pn us : ℝ) :
    ∃ (l : A → ℝ) (c : Θ → ℝ) (w : ℝ), (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      (∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ a, l a ≠ 0 → a ∈ E.Astar (fun θ => b θ * (p0 + (R + pn * w) * c θ))) ∧
      (∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1) ∧
      (∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0) ∧
      (∀ w' ∈ Set.Icc (0 : ℝ) 1, w' * (imitV E b (∑ a, l a * E.us a) - us) ≤
        w * (imitV E b (∑ a, l a * E.us a) - us)) := by
  have hf : Continuous fun q : ℝ × ℝ => q.2 * (imitV E b q.1 - us) := by
    unfold imitV; fun_prop
  have hfc : ∀ v, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun w => w * (imitV E b v - us)) := by
    intro v
    refine ⟨convex_Icc 0 1, fun x _ y _ a c _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  have hβ : Continuous fun q : (Θ → ℝ) × ℝ => fun θ => b θ * (p0 + (R + pn * q.2) * q.1 θ) := by
    fun_prop
  obtain ⟨l, c, w, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    FixedPt2.continuation_fixed_point2 E (Set.Icc (0 : ℝ) 1) ⟨0, by simp⟩ isCompact_Icc
      (convex_Icc 0 1) (fun v w => w * (imitV E b v - us)) hf hfc
      (fun c w => fun θ => b θ * (p0 + (R + pn * w) * c θ)) hβ E.uState
  exact ⟨l, c, w, h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem br_cases {w k : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ w' ∈ Set.Icc (0 : ℝ) 1, w' * k ≤ w * k) : (0 < k → w = 1) ∧ (k < 0 → w = 0) := by
  constructor
  · intro hk
    have := h 1 ⟨zero_le_one, le_rfl⟩
    have : 1 ≤ w := by nlinarith
    linarith [hw.2]
  · intro hk
    have := h 0 ⟨le_rfl, zero_le_one⟩
    have : w ≤ 0 := by nlinarith
    linarith [hw.1]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A)
theorem fpC_good {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) {θ1 : Θ} {η us c1 : ℝ} (hη : 0 < η)
    (hmarg : ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ b θ) →
      Marg.poolVal E b m ≤ E.uState θ1 - η ∧ (c1 ≤ b θ1 - m θ1 → Marg.poolVal E b m ≤ us - η))
    (hbθ1 : 2 * c1 ≤ b θ1)
    {p0 R pn : ℝ} (hp0 : 0 < p0) (hR : 0 ≤ R) (hpn : 0 < pn) (hs1 : 4 * p0 ≤ pn)
    (hs2 : 4 * p0 * UB E < η * pn)
    {l : A → ℝ} {c : Θ → ℝ} {w : ℝ} (hl0 : ∀ a, 0 ≤ l a) (hl1 : ∑ a, l a = 1)
    (hc : ∀ θ, 0 ≤ c θ ∧ c θ ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ a, l a ≠ 0 → a ∈ E.Astar (fun θ => b θ * (p0 + (R + pn * w) * c θ)))
    (hfp1 : ∀ θ, E.uState θ < ∑ a, l a * E.us a → c θ = 1)
    (hfp0 : ∀ θ, ∑ a, l a * E.us a < E.uState θ → c θ = 0)
    (hbr : ∀ w' ∈ Set.Icc (0 : ℝ) 1, w' * (imitV E b (∑ a, l a * E.us a) - us) ≤
      w * (imitV E b (∑ a, l a * E.us a) - us)) :
    w < 1 / 2 ∧ imitV E b (∑ a, l a * E.us a) ≤ us ∧
      w * (us - imitV E b (∑ a, l a * E.us a)) = 0 := by
  set v := ∑ a, l a * E.us a with hv
  have hvB : |v| ≤ UB E := abs_v_le E hl0 hl1
  have hUB : 0 ≤ UB E := le_trans (abs_nonneg _) hvB
  have hbr' := br_cases hw hbr
  have hw_small : w < 1 / 2 := by
    by_contra hge
    push Not at hge
    set R' := R + pn * w with hR'
    have hR'0 : 0 ≤ R' := by nlinarith [hw.1]
    have hR'2 : pn / 2 ≤ R' := by nlinarith
    have hpR : 0 < p0 + R' := by linarith
    have hAeq : E.Astar (poolM b p0 R' c) = E.Astar (fun θ => b θ * (p0 + R' * c θ)) := by
      have := Astar_div E hpR (fun θ => b θ * (p0 + R' * c θ))
      rw [← this]; rfl
    have hvu : v ≤ E.uBar (poolM b p0 R' c) :=
      val_le_uBar E hl0 hl1 fun a ha => by rw [hAeq]; exact hA a ha
    obtain ⟨hm0, hmb, hvP, himP, hθ⟩ := pool_bounds E hb hp0 hR'0 hc hvB hfp1 hfp0 hvu
    obtain ⟨hP1, hP2⟩ := hmarg _ hm0 hmb
    have hvθ1 : v < E.uState θ1 := by linarith
    have hs : p0 / (p0 + R') ≤ 2 * p0 / pn := by
      rw [div_le_div_iff₀ hpR hpn]; nlinarith
    have hs' : p0 / (p0 + R') ≤ 1 / 2 := by
      refine hs.trans ?_; rw [div_le_iff₀ hpn]; linarith
    have hrev : c1 ≤ b θ1 - poolM b p0 R' c θ1 := by
      rw [hθ θ1 hvθ1]
      have := hb.1 θ1
      nlinarith
    have hP := hP2 hrev
    have hlt : imitV E b v - us < 0 := by
      unfold imitV
      have : p0 / (p0 + R') * (2 * UB E) ≤ 2 * p0 / pn * (2 * UB E) :=
        mul_le_mul_of_nonneg_right hs (by linarith)
      have h4 : 2 * p0 / pn * (2 * UB E) < η := by
        rw [show 2 * p0 / pn * (2 * UB E) = 4 * p0 * UB E / pn by ring, div_lt_iff₀ hpn]
        linarith
      linarith
    have := hbr'.2 hlt
    linarith
  have himit : imitV E b v ≤ us := by
    by_contra hgt
    push Not at hgt
    have := hbr'.1 (by linarith)
    linarith
  refine ⟨hw_small, himit, ?_⟩
  rcases himit.lt_or_eq with hlt | heq
  · rw [hbr'.2 (by linarith), zero_mul]
  · rw [heq, sub_self, mul_zero]
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
open Classical in
noncomputable def RloE (n : ℕ) : ℝ :=
  (∑' t, if t = 0 ∨ NtopOf p = some t ∨ n ≤ t then 0 else p t).toReal
def FPC (b : Θ → ℝ) (p0 R pn us : ℝ) (q : (A → ℝ) × (Θ → ℝ) × ℝ) : Prop :=
  (∀ a, 0 ≤ q.1 a) ∧ ∑ a, q.1 a = 1 ∧ (∀ θ, 0 ≤ q.2.1 θ ∧ q.2.1 θ ≤ 1) ∧
    q.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ a, q.1 a ≠ 0 → a ∈ E.Astar (fun θ => b θ * (p0 + (R + pn * q.2.2) * q.2.1 θ))) ∧
    (∀ θ, E.uState θ < ∑ a, q.1 a * E.us a → q.2.1 θ = 1) ∧
    (∀ θ, ∑ a, q.1 a * E.us a < E.uState θ → q.2.1 θ = 0) ∧
    (∀ w' ∈ Set.Icc (0 : ℝ) 1, w' * (imitV E b (∑ a, q.1 a * E.us a) - us) ≤
      q.2.2 * (imitV E b (∑ a, q.1 a * E.us a) - us))
theorem fpc_exists (b : Θ → ℝ) (p0 R pn us : ℝ) : ∃ q, FPC E b p0 R pn us q := by
  obtain ⟨l, c, w, h⟩ := fpC_exists E b p0 R pn us
  exact ⟨(l, c, w), h⟩
noncomputable def fpcD (b : Θ → ℝ) (p0 R pn us : ℝ) : (A → ℝ) × (Θ → ℝ) × ℝ :=
  Classical.choose (fpc_exists E b p0 R pn us)
theorem fpcD_spec (b : Θ → ℝ) (p0 R pn us : ℝ) : FPC E b p0 R pn us (fpcD E b p0 R pn us) :=
  Classical.choose_spec (fpc_exists E b p0 R pn us)
noncomputable def recF (n : ℕ) (a : A) (x : Experiment Θ × ℕ) : HeadData Θ A :=
  let q := fpcD E (naiveBelief E [x]) (p 0).toReal (RloE p n) (p n).toReal (E.us a)
  recC E p n a (toPMF q.1) q.2.1 q.2.2 x
theorem recF_ok {n : ℕ} {a : A} {x : Experiment Θ × ℕ} (hp0 : p 0 ≠ 0) (hn1 : 1 ≤ n)
    (hpn : p n ≠ 0) (hnt : NtopOf p ≠ some n) (hN : ∀ N, NtopOf p = some N → n < N)
    (hnr : ¬ Revealed [x]) (hS : (St [x]).Nonempty) (hA : E.Astar (naiveBelief E [x]) = {a})
    (hmin : E.uState (thG E [x]) ≤ E.us a) {D : ℝ}
    (hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - naiveBelief E [x] θ| ≤ D → 0 < ∑ θ, β θ ∧ E.Astar β = {a})
    (hsmall : 1 - (p n).toReal ≤ D * (p n).toReal / 2)
    {θ1 : Θ} {η c1 : ℝ} (hη : 0 < η)
    (hmarg : ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ naiveBelief E [x] θ) →
      Marg.poolVal E (naiveBelief E [x]) m ≤ E.uState θ1 - η ∧
        (c1 ≤ naiveBelief E [x] θ1 - m θ1 → Marg.poolVal E (naiveBelief E [x]) m ≤ E.us a - η))
    (hbθ1 : 2 * c1 ≤ naiveBelief E [x] θ1)
    (hs1 : 4 * (p 0).toReal ≤ (p n).toReal) (hs2 : 4 * (p 0).toReal * UB E < η * (p n).toReal) :
    LocOK E p x (recF E p n a x) ∧ DomLoc E p x (recF E p n a x) := by
  classical
  set b := naiveBelief E [x] with hbdef
  have hb := naiveBelief_simplex' E hS
  set q := fpcD E b (p 0).toReal (RloE p n) (p n).toReal (E.us a) with hq
  obtain ⟨hl0, hl1, hc, hw, hAq, hfp1, hfp0, hbr⟩ := fpcD_spec E b (p 0).toReal (RloE p n)
    (p n).toReal (E.us a)
  rw [← hq] at hl0 hl1 hc hw hAq hfp1 hfp0 hbr
  have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
  have hpn' : 0 < (p n).toReal := ENNReal.toReal_pos hpn (PMF.apply_ne_top _ _)
  have hR : 0 ≤ RloE p n := ENNReal.toReal_nonneg
  obtain ⟨hwlt, himit, hwz⟩ := fpC_good E hb hη hmarg hbθ1 hp0' hR hpn' hs1 hs2 hl0 hl1 hc hw hAq
    hfp1 hfp0 hbr
  have hlv : lval E (toPMF q.1) = ∑ a, q.1 a * E.us a := lval_toPMF E hl0 hl1
  have hrec : recF E p n a x = recC E p n a (toPMF q.1) q.2.1 q.2.2 x := rfl
  have himit' : ∑ θ, b θ * max (E.uState θ) (lval E (toPMF q.1)) ≤ E.us a := by
    rw [hlv]; exact himit
  have hvle : lval E (toPMF q.1) ≤ ∑ θ, b θ * max (E.uState θ) (lval E (toPMF q.1)) := by
    calc lval E (toPMF q.1) = ∑ θ, b θ * lval E (toPMF q.1) := by
          rw [← Finset.sum_mul, hb.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hb.1 θ)
  refine ⟨fun σ0 H hH hDom => ?_, ⟨fun _ => ?_, fun _ => ?_⟩⟩
  rotate_left
  · show lval E (toPMF q.1) ≤ E.us a
    exact hvle.trans himit'
  · show ∑ θ, naiveBelief E [x] θ * max (E.uState θ) (lval E (toPMF q.1)) ≤ E.us a
    exact himit'
  rw [hrec] at hH
  set d := mkD E σ0 (NtopOf p) H
  have hm : d.m x = n := by show (H x).m = n; rw [hH]; rfl
  have hwI : d.wI x = q.2.2 := by show (H x).wI = _; rw [hH]; rfl
  have hcL : d.cL x = q.2.1 := by show (H x).cL = _; rw [hH]; rfl
  have hnt' : ¬ IsTop d (d.m x) := by rw [hm]; exact hnt
  refine headOK_cert hH hn1 hnr hS hc (fun θ h => hfp1 θ (hlv ▸ h)) (fun θ h => hfp0 θ (hlv ▸ h))
    himit' hw.1 hw.2 (by rw [hlv]; exact hwz) (fun _ => ?_) (fun hne a' ha' => ?_)
  · refine hHM_cert hH hDom hn1 hnt hnr hS hA hmin hw.1 hw.2 hnear
      (mul_pos hpn' (by linarith)) ?_
    have := hiW_tpW_le E p d hnr (by rw [hm]; exact hn1)
    rw [hm] at this
    have hpn1 : (p n).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p n)
      simpa using this
    have hD : 0 ≤ D * (p n).toReal := by linarith
    nlinarith [mul_nonneg hD (by linarith : (0:ℝ) ≤ 1 / 2 - q.2.2)]
  ·
    have hm1 : 1 ≤ d.m x := by rw [hm]; exact hn1
    have hrevW := revW_cert (E := E) p hnr hm1 hnt' (by rw [hwI]; exact hw.1) (by rw [hwI]; exact hw.2)
    have htopW := topW_cert (E := E) p hnr hm1 (fun N hN' => by rw [hm]; exact hN N hN')
    have hS0 : (∑' t, if t = 0 ∨ IsTop d t ∨ d.m x ≤ t then 0 else p t) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← PMF.tsum_coe p]
      exact ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp
    have hrevR : (revW d E p x).toReal = RloE p n + (p n).toReal * q.2.2 := by
      rw [hrevW, ENNReal.toReal_add hS0 (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        ENNReal.ofReal_ne_top), ENNReal.toReal_mul, hm, hwI, ENNReal.toReal_ofReal hw.1]
      unfold RloE
      congr 2
      refine tsum_congr fun t => ?_
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1) | (exfalso; exact h1 h2)
    have hJ : d.Jf [x] ∈ LP.jointSet E (naiveBelief E [x]) := by
      have hJx : d.Jf [x] = (H x).J0 := by
        show (if ([x] : Hist Θ).length = 1 then (H (hd [x])).J0 else
          optJ E (vJ (mkD0 E σ0 (NtopOf p) H) [x]) (naiveBelief E [x])) = _
        rw [if_pos List.length_singleton]; rfl
      rw [hJx, hH]; exact (optJ_spec E hb.1).1
    set β := numB (p 0).toReal (revW d E p x).toReal (topW d E p x).toReal (naiveBelief E [x])
      (d.cL x) (d.Jf [x]) with hβ
    have hβe : β = fun θ => b θ * ((p 0).toReal + (RloE p n + (p n).toReal * q.2.2) * q.2.1 θ) := by
      funext θ
      rw [hβ]; unfold numB
      rw [hrevR, htopW, hcL, ENNReal.toReal_zero, zero_mul, add_zero]
    have hpos : 0 < ∑ θ, β θ := by
      rw [hβe]
      have : (p 0).toReal ≤ ∑ θ, b θ * ((p 0).toReal + (RloE p n + (p n).toReal * q.2.2) * q.2.1 θ) := by
        calc (p 0).toReal = ∑ θ, b θ * (p 0).toReal := by rw [← Finset.sum_mul, hb.2, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun θ _ => by
              have h1 := hb.1 θ
              have h2 : 0 ≤ (RloE p n + (p n).toReal * q.2.2) * q.2.1 θ :=
                mul_nonneg (by nlinarith [hw.1]) (hc θ).1
              nlinarith
      linarith
    have hbel : recvBelief (νD E p d) p [x] = fun θ => β θ / ∑ θ', β θ' := by
      funext θ
      exact recvBelief_headD_real d E p hDom hnr (by rw [hcL]; exact hc) hJ
        (sum_naiveLik_pos E hS) hpos θ
    have ha'' : q.1 a' ≠ 0 := by
      intro h0; apply ha'
      have h1 : (toPMF q.1 a').toReal = 0 := by rw [toPMF_toReal hl0 hl1]; exact h0
      exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right (PMF.apply_ne_top _ _)
    rw [hbel, Astar_div E hpos β, hβe]
    exact hAq a' ha''
theorem recVal_recF_ge {n : ℕ} {a : A} (x : Experiment Θ × ℕ) (hn1 : 1 ≤ n)
    (hnt : NtopOf p ≠ some n) {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    (p n).toReal * E.us a - (1 - (p n).toReal) * UB E ≤ recVal E p (recF E p n a x) x b :=
  recVal_recC_ge x hn1 hnt hb
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem abs_uBar_le' (π : Θ → ℝ) : |E.uBar π| ≤ UB E := by
  refine (Infra.abs_uBar_le E π).trans ?_
  unfold usBound UB
  have := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) => abs_nonneg (E.uState θ)
  linarith
theorem Phi0_ge_top {p0 pm pN : ℝ} (hp0 : 0 ≤ p0) (hpm : 0 ≤ pm) (hpN : 0 ≤ pN) {b : Θ → ℝ}
    {q : FPpar Θ A} (hq : (b, q) ∈ FPgraph E p0 pm pN) :
    pN * E.uBar b - (p0 + pm) * UB E ≤ Phi0 E p0 pm pN (b, q) := by
  obtain ⟨hb, ⟨h0, h1, -, -, -⟩, hJ, -, hopt⟩ := hq
  set v := ∑ a, q.1 a * E.us a
  have hv := abs_v_le E h0 h1
  rw [abs_le] at hv
  have hmax : v ≤ ∑ θ, b θ * max (E.uState θ) v := by
    calc v = ∑ θ, b θ * v := by rw [← Finset.sum_mul, hb.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hb.1 θ)
  have hl := LP.uBar_le_lpVal E v hb
  unfold Phi0
  show pN * E.uBar b - (p0 + pm) * UB E ≤ p0 * v + pm * ∑ θ, b θ * max (E.uState θ) v +
    pN * LP.lpObj E v q.2.2
  nlinarith [mul_le_mul_of_nonneg_left hl hpN, mul_le_mul_of_nonneg_left hopt hpN,
    mul_le_mul_of_nonneg_left hmax hpm]
theorem Wb_ge_top {b : Θ → ℝ} (hb : b ∈ stdSimplex ℝ Θ) :
    E.uBar b - 2 * (1 - RtE p (NtopOf p)) * UB E ≤ Wb E p b := by
  have hsum := mass_sum p (NtopOf p)
  have h0 := (ENNReal.toReal_nonneg (a := p 0))
  have hm := RmE_nonneg p (NtopOf p)
  have ht := RtE_nonneg p (NtopOf p)
  have hu := abs_uBar_le' E b
  rw [abs_le] at hu
  unfold Wb
  split_ifs with hp0
  · unfold W00
    have h1 : |∑ θ, b θ * E.uState θ| ≤ UB E := by
      calc |∑ θ, b θ * E.uState θ| ≤ ∑ θ, |b θ * E.uState θ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ θ, b θ * UB E := Finset.sum_le_sum fun θ _ => by
            rw [abs_mul, abs_of_nonneg (hb.1 θ)]
            exact mul_le_mul_of_nonneg_left (abs_uState_le' E θ) (hb.1 θ)
        _ = UB E := by rw [← Finset.sum_mul, hb.2, one_mul]
    rw [abs_le] at h1
    have hl := LP.uBar_le_lpVal E (mU E b) hb
    rw [hp0, ENNReal.toReal_zero] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hl ht, mul_le_mul_of_nonneg_left h1.1 hm]
  · have hp0' : 0 < (p 0).toReal := ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
    obtain ⟨q, hq, he⟩ := W0_attained E hp0' hm ht hb
    unfold W0p
    rw [← he]
    have := Phi0_ge_top E h0 hm ht hq
    nlinarith
noncomputable def W1 (Pts : Finset (Θ → ℝ)) (K : ℝ) (b : Θ → ℝ) : ℝ := by
  classical
  exact if b ∈ Pts then max (E.uBar b - K) (-UB E) else -UB E
theorem W1_ge (Pts : Finset (Θ → ℝ)) (K : ℝ) (b : Θ → ℝ) : -UB E ≤ W1 E Pts K b := by
  unfold W1; split_ifs
  · exact le_max_right _ _
  · exact le_rfl
theorem abs_W1_le (Pts : Finset (Θ → ℝ)) {K : ℝ} (hK : 0 ≤ K) (b : Θ → ℝ) :
    |W1 E Pts K b| ≤ UB E := by
  have hu := abs_uBar_le' E b
  have hUB : 0 ≤ UB E := le_trans (abs_nonneg _) hu
  rw [abs_le] at hu ⊢
  unfold W1; split_ifs
  · exact ⟨by linarith [le_max_right (E.uBar b - K) (-UB E)], max_le (by linarith) (by linarith)⟩
  · exact ⟨le_rfl, by linarith⟩
theorem W1_usc (Pts : Finset (Θ → ℝ)) (K : ℝ) (s : Set (Θ → ℝ)) :
    UpperSemicontinuousOn (W1 E Pts K) s := by
  classical
  intro b0 _ y hy
  have hge := W1_ge E Pts K b0
  have hfin : IsClosed ((Pts.erase b0 : Finset (Θ → ℝ)) : Set (Θ → ℝ)) :=
    (Finset.finite_toSet _).isClosed
  have hnot : b0 ∉ ((Pts.erase b0 : Finset (Θ → ℝ)) : Set (Θ → ℝ)) := by simp
  filter_upwards [nhdsWithin_le_nhds (hfin.isOpen_compl.mem_nhds hnot)] with b hb
  by_cases he : b = b0
  · rw [he]; exact hy
  · have : b ∉ Pts := by
      intro hmem; exact hb (by simp [he, hmem])
    unfold W1; rw [if_neg this]; linarith
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA MeasureTheory
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem exists_pos_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i, m ≤ f i := by
  classical
  by_cases h : Nonempty ι
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty f, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hi]; exact hf i
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ h⟩
variable [Nonempty A] (E : Environment Θ A)
def MargAt (η r : ℝ) (πs : Θ → ℝ) (θ1 : Θ) : Prop :=
  r ≤ πs θ1 / 2 ∧ ∀ μ ∈ stdSimplex ℝ Θ, ‖μ - πs‖ ≤ r →
    ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ μ θ) →
      Marg.poolVal E μ m ≤ E.uState θ1 - η ∧
      (πs θ1 / 4 ≤ μ θ1 - m θ1 → Marg.poolVal E μ m ≤ E.uBar πs - η)
theorem MargAt_mono {η r η' r' : ℝ} {πs : Θ → ℝ} {θ1 : Θ} (h : MargAt E η r πs θ1)
    (hη : η' ≤ η) (hr : r' ≤ r) : MargAt E η' r' πs θ1 := by
  refine ⟨hr.trans h.1, fun μ hμ hd m hm0 hm1 => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 μ hμ (hd.trans hr) m hm0 hm1
  exact ⟨by linarith, fun hc => by linarith [h2 hc]⟩
theorem margin_unif {σstar : ProbabilityMeasure (Belief Θ)} (hA2 : E.IsUniqueOptimal σstar) :
    ∃ ηm > 0, ∃ rm > 0, ∀ πs : Belief Θ, Induces σstar πs → ∀ θ1 : Θ,
      0 < (πs : Θ → ℝ) θ1 → E.uBar πs < E.uState θ1 → MargAt E ηm rm (πs : Θ → ℝ) θ1 := by
  classical
  obtain ⟨q0, b0, -, hσ⟩ := unique_optimal_finite E hA2
  have hpair : ∀ i : A × Θ, ∃ η > 0, ∃ r > 0, (Induces σstar (b0 i.1) →
      0 < (b0 i.1 : Θ → ℝ) i.2 → E.uBar (b0 i.1) < E.uState i.2 →
        MargAt E η r (b0 i.1 : Θ → ℝ) i.2) := by
    intro i
    by_cases hP : Induces σstar (b0 i.1) ∧ 0 < (b0 i.1 : Θ → ℝ) i.2 ∧
        E.uBar (b0 i.1) < E.uState i.2
    · obtain ⟨η, hη, r, hr, hm⟩ := Marg.margin E hA2 hP.1 hP.2.1 hP.2.2
      refine ⟨η, hη, min r ((b0 i.1 : Θ → ℝ) i.2 / 2), lt_min hr (by linarith [hP.2.1]),
        fun _ _ _ => ⟨min_le_right _ _, fun μ hμ hd m hm0 hm1 => hm μ hμ (hd.trans (min_le_left _ _))
          m hm0 hm1⟩⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hP⟩
  choose ηf hηf rf hrf hspec using hpair
  obtain ⟨ηm, hηm, hηle⟩ := exists_pos_le ηf hηf
  obtain ⟨rm, hrm, hrle⟩ := exists_pos_le rf hrf
  refine ⟨ηm, hηm, rm, hrm, fun πs hπ θ1 hθ1 hnc => ?_⟩
  have hπ' := hπ
  rw [hσ, induces_ofPMF_iff] at hπ'
  obtain ⟨a0, -, ha0⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hπ')
  subst ha0
  exact MargAt_mono E (hspec (a0, θ1) hπ hθ1 hnc) (hηle (a0, θ1)) (hrle (a0, θ1))
end Dsn
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA MeasureTheory
variable {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A] [DecidableEq A]
theorem tsum_ite_le_one_sub (p : PMF ℕ) (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (hQ : Q n) :
    (∑' t, if Q t then 0 else p t).toReal ≤ 1 - (p n).toReal := by
  classical
  have hle : (∑' t, if Q t then 0 else p t) ≤ ∑' t, if t = n then 0 else p t :=
    ENNReal.tsum_le_tsum fun t => by
      by_cases ht : t = n
      · subst ht; rw [if_pos hQ, if_pos rfl]
      · rw [if_neg ht]; split_ifs <;> simp
  have hrest : (∑' t, if t = n then 0 else p t) = 1 - p n := by
    have e := ENNReal.tsum_eq_add_tsum_ite (f := fun t => p t) n
    rw [PMF.tsum_coe] at e
    rw [e, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]
    exact tsum_congr fun t => by split_ifs <;> rfl
  rw [hrest] at hle
  calc _ ≤ (1 - p n).toReal := ENNReal.toReal_mono (by simp) hle
    _ = 1 - (p n).toReal := by
        rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
theorem RtE_le_of_ne (p : PMF ℕ) {n : ℕ} (hn : NtopOf p ≠ some n) :
    RtE p (NtopOf p) ≤ 1 - (p n).toReal := by
  classical
  unfold RtE
  exact tsum_ite_le_one_sub p n _ (Or.inr hn)
theorem RtE_ge_top (p : PMF ℕ) {n : ℕ} (hn : NtopOf p = some n) (hn1 : n ≠ 0) :
    (p n).toReal ≤ RtE p (NtopOf p) := by
  classical
  unfold RtE
  refine ENNReal.toReal_mono ?_ ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← PMF.tsum_coe p]
    exact ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp
  · refine le_trans ?_ (ENNReal.le_tsum n)
    rw [if_neg (by push Not; exact ⟨hn1, hn⟩)]
theorem p0_le_one_sub (p : PMF ℕ) {n : ℕ} (hn : n ≠ 0) : (p 0).toReal ≤ 1 - (p n).toReal := by
  classical
  have := tsum_ite_le_one_sub p n (fun t => t ≠ 0) hn
  have h2 : (p 0).toReal ≤ (∑' t, if t ≠ 0 then 0 else p t).toReal := by
    refine ENNReal.toReal_mono ?_ ?_
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← PMF.tsum_coe p]
      exact ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp
    · refine le_trans ?_ (ENNReal.le_tsum 0)
      simp
  linarith
variable [Nonempty A] (E : Environment Θ A) (p : PMF ℕ)
theorem good_point {x : Experiment Θ × ℕ} (hS : (St [x]).Nonempty) {a : A}
    (hA : E.Astar (naiveBelief E [x]) = {a}) {D : ℝ}
    (hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - naiveBelief E [x] θ| ≤ D → 0 < ∑ θ, β θ ∧ E.Astar β = {a})
    {n : ℕ} (hpn : p n ≠ 0) (hcase : n = 0 ∨ NtopOf p ≠ some n) {e ηm : ℝ}
    (he : 1 - (p n).toReal ≤ e) (heD : e ≤ D / 4) (he8 : e ≤ 1 / 8)
    (heη : 8 * e * (UB E + 1) ≤ ηm) (hηm : 0 < ηm)
    (hmarg : ∀ θ1, naiveBelief E [x] θ1 ≠ 0 → E.us a < E.uState θ1 →
      ∃ πs : Θ → ℝ, ∃ rm : ℝ, MargAt E ηm rm πs θ1 ∧ ‖naiveBelief E [x] - πs‖ ≤ rm ∧
        E.uBar πs = E.us a) :
    ∃ r, LocOK E p x r ∧ DomLoc E p x r ∧
      E.us a - 2 * e * UB E ≤ recVal E p r x (naiveBelief E [x]) := by
  classical
  set nb := naiveBelief E [x] with hnbdef
  have hb := naiveBelief_simplex' E hS
  have hUB : 0 ≤ UB E := le_trans (abs_nonneg _) (abs_us_le E a)
  have hua := abs_us_le E a
  rw [abs_le] at hua
  have hpn' : 0 < (p n).toReal := ENNReal.toReal_pos hpn (PMF.apply_ne_top _ _)
  have hpn1 : (p n).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p n); simpa using this
  have he0 : 0 ≤ e := by linarith
  have hsum := mass_sum p (NtopOf p)
  have hRm := RmE_nonneg p (NtopOf p)
  have hRt := RtE_nonneg p (NtopOf p)
  have hcleS : 0 ≤ ∑ θ, nb θ * (1 - cle E (E.us a) θ) :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hb.1 θ) (by linarith [(cle_mem E (E.us a) θ).2])
  have hcle1 : ∑ θ, nb θ * (1 - cle E (E.us a) θ) ≤ 1 :=
    (Finset.sum_le_sum fun θ _ => mul_le_of_le_one_right (hb.1 θ)
      (by linarith [(cle_mem E (E.us a) θ).1])).trans_eq hb.2
  have hrecE : RmE p (NtopOf p) * ∑ θ, nb θ * (1 - cle E (E.us a) θ) + 2 * RtE p (NtopOf p) ≤ D →
      RtE p (NtopOf p) ≤ e → ∃ r, LocOK E p x r ∧ DomLoc E p x r ∧
        E.us a - 2 * e * UB E ≤ recVal E p r x nb := by
    intro hsm hRte
    refine ⟨recE E a x, locOK_rec0 E p (recE_ok E p hS hA hnear hsm), domLoc_m0 E p rfl x, ?_⟩
    have := recVal_recE E p a x hS
    nlinarith
  rcases hcase with hn0 | hnt
  ·
    subst hn0
    refine hrecE ?_ (by linarith)
    nlinarith
  by_cases hn0 : n = 0
  · subst hn0
    refine hrecE ?_ (by linarith)
    nlinarith
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hRte : RtE p (NtopOf p) ≤ 1 - (p n).toReal := RtE_le_of_ne p hnt
  have hN : ∀ N, NtopOf p = some N → n < N := by
    intro N hN
    rcases lt_trichotomy n N with h | h | h
    · exact h
    · subst h; exact absurd hN hnt
    · exact absurd (NtopOf_max p N hN n h) hpn
  by_cases hcred : ∃ θ1, nb θ1 ≠ 0 ∧ E.us a < E.uState θ1
  ·
    obtain ⟨θ1, hθ1, hlt⟩ := hcred
    obtain ⟨πs, rm, hM, hd, hu⟩ := hmarg θ1 hθ1 hlt
    have hrm0 : 0 ≤ rm := le_trans (norm_nonneg _) hd
    have hcoord : |nb θ1 - πs θ1| ≤ rm := by
      have := norm_le_pi_norm (nb - πs) θ1
      simp only [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans hd
    rw [abs_le] at hcoord
    have hπ1 : 0 ≤ πs θ1 := by linarith [hM.1]
    have hbθ1 : 2 * (πs θ1 / 4) ≤ nb θ1 := by linarith [hM.1]
    have hmg : ∀ m : Θ → ℝ, (∀ θ, 0 ≤ m θ) → (∀ θ, m θ ≤ nb θ) →
        Marg.poolVal E nb m ≤ E.uState θ1 - ηm ∧
          (πs θ1 / 4 ≤ nb θ1 - m θ1 → Marg.poolVal E nb m ≤ E.us a - ηm) := by
      intro m hm0 hm1
      obtain ⟨h1, h2⟩ := hM.2 nb hb hd m hm0 hm1
      exact ⟨h1, fun hc => hu ▸ h2 hc⟩
    have hfull : ∑ θ, nb θ * E.uState θ ≤ E.us a := by
      have := (hmg 0 (fun _ => le_rfl) (fun θ => hb.1 θ)).2 (by simp; linarith)
      unfold Marg.poolVal at this
      simp at this
      linarith
    have hmin : E.uState (thG E [x]) ≤ E.us a := by
      refine le_trans ?_ hfull
      calc E.uState (thG E [x]) = ∑ θ, nb θ * E.uState (thG E [x]) := by
            rw [← Finset.sum_mul, hb.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun θ _ => by
            by_cases h : nb θ = 0
            · rw [h, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (thG_le E hS (mem_St_of_naiveBelief E h)) (hb.1 θ)
    have hnr : ¬ Revealed [x] := by
      rintro ⟨θ, hθ⟩
      have hnb := naiveBelief_single_of' E hθ
      have hθθ : θ1 = θ := by
        by_contra hne
        apply hθ1
        rw [hnbdef, hnb, Pi.single_apply, if_neg hne]
      have hA' : E.Astar (Pi.single θ 1) = {a} := by rw [← hnb]; exact hA
      have : E.uState θ = E.us a := by unfold Environment.uState; exact uBar_eq_of_single hA'
      rw [← hθθ] at this
      linarith
    have hval : ∀ r, (p n).toReal * E.us a - (1 - (p n).toReal) * UB E ≤ recVal E p r x nb →
        E.us a - 2 * e * UB E ≤ recVal E p r x nb := by
      intro r hr
      nlinarith
    by_cases hp0 : p 0 = 0
    · refine ⟨recCU E p n a x, locOK_recCU E p hp0 hn1 hpn hnt hN hnr hS hA hmin hfull hnear ?_,
        domLoc_recCU E p hS hfull, hval _ (recVal_recC_ge x hn1 hnt hb)⟩
      nlinarith
    · have hp0e : (p 0).toReal ≤ e := (p0_le_one_sub p hn0).trans he
      have hok := recF_ok E p hp0 hn1 hpn hnt hN hnr hS hA hmin hnear (D := D) (by nlinarith)
        hηm hmg hbθ1 (by nlinarith) (by nlinarith)
      exact ⟨recF E p n a x, hok.1, hok.2, hval _ (recVal_recF_ge E p x hn1 hnt hb)⟩
  ·
    push Not at hcred
    have hzero : ∑ θ, nb θ * (1 - cle E (E.us a) θ) = 0 := by
      refine Finset.sum_eq_zero fun θ _ => ?_
      by_cases h : nb θ = 0
      · rw [h, zero_mul]
      · have : cle E (E.us a) θ = 1 := by unfold cle; rw [if_pos (hcred θ h)]
        rw [this, sub_self, mul_zero]
    refine hrecE ?_ (by linarith)
    rw [hzero, mul_zero, zero_add]
    linarith
end Dsn
end SelectiveDisclosure
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SelectiveDisclosure
namespace Infra
variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
theorem approx_strict2 [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (Q : PMF (Option A)) (g : Option A → Belief Θ) (w : Option A → ℝ) (q : PMF A)
      (b : A → Belief Θ) (κ : ℝ),
      (∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) ∧
      (∀ x, Q x ≠ 0 → ∀ a ∈ E.Astar (g x : Θ → ℝ), w x ≤ E.us a) ∧
      (1 - η) * E.Vbar - η * ∑ a, |E.us a| ≤ ∑ x, (Q x).toReal * w x ∧
      0 < κ ∧ κ ≤ η ∧ σstar = ofPMF (q.map b) ∧
      (∀ a, q a ≠ 0 → a ∈ E.Astar (b a : Θ → ℝ)) ∧
      (∀ a, (Q (some a)).toReal = (1 - η) * (q a).toReal) ∧ (Q none).toReal = η ∧
      w none = -∑ a, |E.us a| ∧
      (∀ a, ∃ a', E.Astar (g (some a) : Θ → ℝ) = {a'} ∧ E.us a' = E.uBar (b a : Θ → ℝ) ∧
        w (some a) = E.uBar (b a : Θ → ℝ)) ∧
      (∀ a θ, |(g (some a) : Θ → ℝ) θ - (b a : Θ → ℝ) θ| ≤ κ) ∧
      (∀ a θ, (g (some a) : Θ → ℝ) θ ≠ 0 ↔ (b a : Θ → ℝ) θ ≠ 0) := by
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
  have hpB : ∀ π : Belief Θ, ∃ π' : Belief Θ, E.Astar (π' : Θ → ℝ) = {astar π} ∧
      ∀ θ, (π' : Θ → ℝ) θ ≠ 0 → (π : Θ → ℝ) θ ≠ 0 := fun π => by
    obtain ⟨π', hπ', hsupp, h⟩ := hA1 (astar π) π π.2 (hastarA π)
    exact ⟨⟨π', hπ'⟩, h, hsupp⟩
  choose pB hpB hpBs using hpB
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
  refine ⟨qO, g, w, q, b, κ, fun θ => ?_, fun x hx a ha => ?_, ?_, hκ0, ?_, hσ, hqb, fun a => ?_, ?_, rfl,
    fun a => ?_, fun a θ => ?_, fun a θ => ?_⟩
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
  · rw [hκ]; nlinarith
  · rw [hqO_some, ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
  · rw [hqO_none, ENNReal.toReal_ofReal hη0.le]
  · exact ⟨astar (b a), astar_mixB E hκ0.le hκ1 hκ0 (hastarA (b a)) (hpB (b a)), hastarU _, rfl⟩
  · show |(mixB κ hκ0.le hκ1 (b a) (pB (b a)) : Θ → ℝ) θ - (b a : Θ → ℝ) θ| ≤ κ
    rw [mixB_apply]
    have h1 : 0 ≤ (b a : Θ → ℝ) θ := (b a).2.1 θ
    have h2 : 0 ≤ (pB (b a) : Θ → ℝ) θ := (pB (b a)).2.1 θ
    have h3 : (b a : Θ → ℝ) θ ≤ 1 := (abs_le.1 (coord_abs_le (b a) θ)).2
    have h4 : (pB (b a) : Θ → ℝ) θ ≤ 1 := (abs_le.1 (coord_abs_le (pB (b a)) θ)).2
    have : (1 - κ) * (b a : Θ → ℝ) θ + κ * (pB (b a) : Θ → ℝ) θ - (b a : Θ → ℝ) θ =
        κ * ((pB (b a) : Θ → ℝ) θ - (b a : Θ → ℝ) θ) := by ring
    rw [this, abs_mul, abs_of_pos hκ0]
    have : |(pB (b a) : Θ → ℝ) θ - (b a : Θ → ℝ) θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  · show (mixB κ hκ0.le hκ1 (b a) (pB (b a)) : Θ → ℝ) θ ≠ 0 ↔ _
    rw [mixB_apply]
    have h1 : 0 ≤ (b a : Θ → ℝ) θ := (b a).2.1 θ
    have h2 : 0 ≤ (pB (b a) : Θ → ℝ) θ := (pB (b a)).2.1 θ
    have hk1 : 0 < 1 - κ := by rw [hκ]; nlinarith
    constructor
    · intro h hb
      have hp : (pB (b a) : Θ → ℝ) θ = 0 := by
        by_contra hp; exact hpBs (b a) θ hp hb
      rw [hb, hp] at h; simp at h
    · intro hb
      have : 0 < (b a : Θ → ℝ) θ := lt_of_le_of_ne h1 (Ne.symm hb)
      have : 0 < (1 - κ) * (b a : Θ → ℝ) θ := mul_pos hk1 this
      have : 0 ≤ κ * (pB (b a) : Θ → ℝ) θ := mul_nonneg hκ0.le h2
      linarith
end Infra
end SelectiveDisclosure
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
universe u v
namespace SelectiveDisclosure
namespace Dsn
open Play InfraR Unb Bnd Infra CavW ExA MeasureTheory
theorem theorem_3_main {Θ : Type u} {A : Type v} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [DecidableEq A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p : PMF ℕ, (∃ n : ℕ, 1 - ε < (p n).toReal) →
      ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν ∧ E.Vbar - δ < senderPayoff E p σs α := by
  classical
  obtain ⟨σstar, hσU, huniq⟩ := hA2
  have hUO : E.IsUniqueOptimal σstar := ⟨hσU, fun σ' h => huniq σ' h⟩
  obtain ⟨ηm, hηm, rm, hrm, hmarg⟩ := margin_unif E hUO
  set U := UB E with hUdef
  have hUB : 0 ≤ U := le_trans (abs_nonneg _) (abs_us_le E (Classical.arbitrary A))
  set ηa : ℝ := min (min (1 / 2) rm) (δ / (4 * (|E.Vbar| + U + 1))) with hηadef
  have hηa0 : 0 < ηa := lt_min (lt_min (by norm_num) hrm) (by positivity)
  have hηa1 : ηa ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηar : ηa ≤ rm := (min_le_left _ _).trans (min_le_right _ _)
  have hηaδ : ηa * (|E.Vbar| + U) ≤ δ / 4 := by
    have h := min_le_right (min (1 / 2) rm) (δ / (4 * (|E.Vbar| + U + 1)))
    rw [← hηadef] at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg E.Vbar]
  obtain ⟨Q, g, w, q, b, κ, hmean, -, hval, hκ0, hκη, hσ, -, hQs, hQn, hwn, hg1, hgb, hsupp⟩ :=
    approx_strict2 E hA1 σstar hUO ηa hηa0 hηa1
  choose a' ha'A ha'u hwa using hg1
  have hD : ∀ a, ∃ D > 0, D ≤ 1 / 2 ∧ ∀ β : Θ → ℝ, ∑ θ, |β θ - (g (some a) : Θ → ℝ) θ| ≤ D →
      0 < ∑ θ, β θ ∧ E.Astar β = {a' a} := fun a => astar_near E (g (some a)).2 (ha'A a)
  choose Da hDa0 hDa1 hDa using hD
  obtain ⟨Dm, hDm0, hDm⟩ := exists_pos_le Da hDa0
  set ε : ℝ := min (min (Dm / 4) (1 / 8)) (min (ηm / (8 * (U + 1))) (δ / (4 * (U + 1))))
    with hεdef
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity)
    (by positivity))
  have hεD : ε ≤ Dm / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : 8 * ε * (U + 1) ≤ ηm := by
    have h : ε ≤ ηm / (8 * (U + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hεδ : 2 * ε * U ≤ δ / 2 := by
    have h : ε ≤ δ / (4 * (U + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  refine ⟨ε, hε0, fun p ⟨n, hn⟩ => ?_⟩
  have he : 1 - (p n).toReal ≤ ε := by linarith
  have hpn : p n ≠ 0 := by
    intro h; rw [h, ENNReal.toReal_zero] at hn; linarith
  set K : ℝ := 2 * ε * U with hKdef
  have hK0 : 0 ≤ K := by positivity
  set Pts : Finset (Θ → ℝ) :=
    (Finset.univ.filter (fun a => q a ≠ 0)).image (fun a => (g (some a) : Θ → ℝ)) with hPts
  have hW1le : ∀ β, W1 E Pts K β ≤ max (E.uBar β - K) (-U) := by
    intro β; unfold W1; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  obtain ⟨σs, α, ν, hpe, hCv⟩ := pebe_max E p (W1_usc E Pts K _) (C := U)
    (fun μ _ => abs_W1_le E Pts hK0 μ) (by
      intro x hS hlt
      set nb := naiveBelief E [x] with hnb
      have hbS := naiveBelief_simplex' E hS
      have hWb := abs_Wb_le E p hbS
      rw [abs_le] at hWb
      have hmem : nb ∈ Pts := by
        by_contra hm
        have : W1 E Pts K nb = -U := by unfold W1; rw [if_neg hm]
        linarith
      obtain ⟨a, ha, hga⟩ := Finset.mem_image.1 hmem
      have hqa : q a ≠ 0 := (Finset.mem_filter.1 ha).2
      have hAnb : E.Astar nb = {a' a} := by rw [← hga]; exact ha'A a
      have hunb : E.uBar nb = E.us (a' a) := uBar_eq_of_single hAnb
      have hW1 : W1 E Pts K nb = E.us (a' a) - K := by
        unfold W1; rw [if_pos hmem, hunb]
        refine max_eq_left (not_lt.1 fun h => ?_)
        have : W1 E Pts K nb = -U := by unfold W1; rw [if_pos hmem, hunb, max_eq_right h.le]
        linarith
      have hcase : n = 0 ∨ NtopOf p ≠ some n := by
        by_contra hc
        push Not at hc
        have h1 := Wb_ge_top E p hbS
        have h2 := RtE_ge_top p hc.2 hc.1
        rw [hunb] at h1
        nlinarith
      have hnear : ∀ β : Θ → ℝ, ∑ θ, |β θ - nb θ| ≤ Dm → 0 < ∑ θ, β θ ∧ E.Astar β = {a' a} := by
        intro β hβ
        rw [← hga] at hβ
        exact hDa a β (hβ.trans (hDm a))
      have hm : ∀ θ1, nb θ1 ≠ 0 → E.us (a' a) < E.uState θ1 →
          ∃ πs : Θ → ℝ, ∃ r : ℝ, MargAt E ηm r πs θ1 ∧ ‖nb - πs‖ ≤ r ∧
            E.uBar πs = E.us (a' a) := by
        intro θ1 h1 h2
        have hb1 : (b a : Θ → ℝ) θ1 ≠ 0 := by
          rw [← hga] at h1; exact (hsupp a θ1).1 h1
        have hpos : 0 < (b a : Θ → ℝ) θ1 := lt_of_le_of_ne ((b a).2.1 θ1) (Ne.symm hb1)
        have hind : Induces σstar (b a) := by
          rw [hσ, induces_ofPMF_iff]
          rw [PMF.map_apply]
          intro h0
          rw [ENNReal.tsum_eq_zero] at h0
          have := h0 a
          rw [if_pos rfl] at this
          exact hqa this
        refine ⟨b a, rm, hmarg (b a) hind θ1 hpos (by rw [← ha'u a]; exact h2), ?_, (ha'u a).symm⟩
        rw [← hga]
        refine (pi_norm_le_iff_of_nonneg hrm.le).2 fun θ => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact ((hgb a θ).trans hκη).trans hηar
      obtain ⟨r, h1, h2, h3⟩ := good_point E p hS hAnb hnear hpn hcase he hεD hε8 hεη hηm hm
      exact ⟨r, h1, h2, by rw [hW1]; exact h3⟩)
  refine ⟨σs, α, ν, hpe, lt_of_lt_of_le ?_ hCv⟩
  have hsplit := split_le_Cv (usc_max (Wb_usc E p) (W1_usc E Pts K _)) (C := U)
    (fun μ hμ => by
      have h1 := abs_Wb_le E p hμ
      have h2 := abs_W1_le E Pts hK0 μ
      rw [abs_le] at h1 h2 ⊢
      exact ⟨h1.1.trans (le_max_left _ _), max_le h1.2 h2.2⟩)
    (prior_simplex E) (fun x => (Q x).toReal) (fun x => (g x : Θ → ℝ))
    (fun x => ENNReal.toReal_nonneg) (sum_toReal_pmf Q) (fun x => (g x).2) hmean
  refine lt_of_lt_of_le ?_ hsplit
  have hterm : ∀ a, (Q (some a)).toReal * (w (some a) - K) ≤
      (Q (some a)).toReal * max (Wb E p (g (some a))) (W1 E Pts K (g (some a))) := by
    intro a
    by_cases hqa : q a = 0
    · rw [hQs a, hqa, ENNReal.toReal_zero, mul_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine le_trans ?_ (le_max_right _ _)
      have hmem : (g (some a) : Θ → ℝ) ∈ Pts :=
        Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqa⟩, rfl⟩
      unfold W1; rw [if_pos hmem, uBar_eq_of_single (ha'A a), ha'u a, ← hwa a]
      exact le_max_left _ _
  have hnone : (Q none).toReal * (-U) ≤
      (Q none).toReal * max (Wb E p (g none)) (W1 E Pts K (g none)) :=
    mul_le_mul_of_nonneg_left ((W1_ge E Pts K _).trans (le_max_right _ _)) ENNReal.toReal_nonneg
  rw [Fintype.sum_option]
  have hsum2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Fintype.sum_option, hQn, hwn] at hval
  have hQsum : ∑ a, (Q (some a)).toReal = 1 - ηa := by
    have := sum_toReal_pmf Q
    rw [Fintype.sum_option, hQn] at this; linarith
  have hexp : ∑ a, (Q (some a)).toReal * (w (some a) - K) =
      ∑ a, (Q (some a)).toReal * w (some a) - (1 - ηa) * K := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hQsum]
  rw [hexp] at hsum2
  have hV := le_abs_self E.Vbar
  have hV' := neg_abs_le E.Vbar
  have hsabs : 0 ≤ ∑ a, |E.us a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsU : ∑ a, |E.us a| ≤ U := by
    rw [hUdef]; unfold UB
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hV' hηa0.le]
end Dsn
theorem theorem_3_sol {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p : PMF ℕ, (∃ n : ℕ, 1 - ε < (p n).toReal) →
      ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν ∧ E.Vbar - δ < senderPayoff E p σs α := by
  classical
  exact Dsn.theorem_3_main E hA1 hA2 δ hδ
end SelectiveDisclosure
end
open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p : PMF ℕ, (∃ n : ℕ, 1 - ε < (p n).toReal) →
      ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν ∧ E.Vbar - δ < senderPayoff E p σs α :=
  SelectiveDisclosure.theorem_3_sol E hA1 hA2 δ hδ
