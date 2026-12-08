-- Prove2me | solution 1 for MinimaxATE.Learnability.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T01:43:20.500337+00:00
-- url     : https://prove2.me/submissions/834b9e0b-1c94-4bb9-a543-d24ca54cbdb4

import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp


/- Fixed-threshold center counting for the separating-tree entropy argument.
   Mathematical source: Mendelson and Vershynin, Invent. Math. 152 (2003), Proposition 10.
   https://www.math.uci.edu/~rvershyn/papers/inventiones.pdf -/

open Set BartlettNN.Margin
open scoped ENat
namespace MinimaxATE.Covering

variable {I T : Type*}

def CenterShatters (threshold : T → ℝ) (a : ℝ) (H : Set (I → ℝ)) (c : I → Option T) : Prop :=
  ∀ b : I → Bool, ∃ f ∈ H, ∀ i t, c i = some t → a ≤ (f i - threshold t) * pm (b i)

theorem CenterShatters.mono {threshold : T → ℝ} {a : ℝ} {H H' : Set (I → ℝ)}
    {c : I → Option T} (hs : CenterShatters threshold a H c) (h : H ⊆ H') :
    CenterShatters threshold a H' c := by
  intro b
  obtain ⟨f, hf, hall⟩ := hs b
  exact ⟨f, h hf, hall⟩

noncomputable def centers [Fintype I] [Fintype T]
    (threshold : T → ℝ) (a : ℝ) (H : Set (I → ℝ)) : Finset (I → Option T) := by
  classical
  exact Finset.univ.filter (CenterShatters threshold a H)

@[simp] theorem mem_centers [Fintype I] [Fintype T]
    {threshold : T → ℝ} {a : ℝ} {H : Set (I → ℝ)} {c : I → Option T} :
    c ∈ centers threshold a H ↔ CenterShatters threshold a H c := by
  classical simp [centers]

theorem center_common_none {threshold : T → ℝ} {a : ℝ} (ha : 0 < a) {A B : Set (I → ℝ)}
    {c : I → Option T} {i : I} {s : T}
    (hA : ∀ f ∈ A, f i ≤ threshold s - a) (hB : ∀ f ∈ B, threshold s + a ≤ f i)
    (hl : CenterShatters threshold a A c) (hh : CenterShatters threshold a B c) : c i = none := by
  cases hc : c i with
  | none => rfl
  | some t =>
    obtain ⟨f, hf, hf'⟩ := hl (fun _ => true)
    obtain ⟨g, hg, hg'⟩ := hh (fun _ => false)
    have h₁ := hf' i t hc
    have h₂ := hg' i t hc
    simp [pm] at h₁ h₂
    linarith [hA f hf, hB g hg]

theorem center_augment [DecidableEq I] {threshold : T → ℝ} {a : ℝ} {A B H : Set (I → ℝ)}
    {c : I → Option T} {i : I} {s : T} (hAH : A ⊆ H) (hBH : B ⊆ H)
    (hA : ∀ f ∈ A, f i ≤ threshold s - a) (hB : ∀ f ∈ B, threshold s + a ≤ f i)
    (hl : CenterShatters threshold a A c) (hh : CenterShatters threshold a B c) :
    CenterShatters threshold a H (Function.update c i (some s)) := by
  intro b
  cases hb : b i with
  | false =>
    obtain ⟨f, hf, h⟩ := hl b
    refine ⟨f, hAH hf, fun j t ht => ?_⟩
    by_cases hj : j = i
    · subst j
      have hts : t = s := by simpa using ht.symm
      subst t
      simp [pm, hb]
      linarith [hA f hf]
    · exact h j t (by simpa [Function.update_of_ne hj] using ht)
  | true =>
    obtain ⟨f, hf, h⟩ := hh b
    refine ⟨f, hBH hf, fun j t ht => ?_⟩
    by_cases hj : j = i
    · subst j
      have hts : t = s := by simpa using ht.symm
      subst t
      simp [pm, hb]
      linarith [hB f hf]
    · exact h j t (by simpa [Function.update_of_ne hj] using ht)

theorem center_aug_not_left [DecidableEq I] {threshold : T → ℝ} {a : ℝ} (ha : 0 < a)
    {A : Set (I → ℝ)} {c : I → Option T} {i : I} {s : T} (hA : ∀ f ∈ A, f i ≤ threshold s - a) :
    ¬ CenterShatters threshold a A (Function.update c i (some s)) := by
  intro hs
  obtain ⟨f, hf, h⟩ := hs (fun _ => true)
  have hh := h i s (Function.update_self _ _ _)
  simp [pm] at hh
  linarith [hA f hf]

theorem center_aug_not_right [DecidableEq I] {threshold : T → ℝ} {a : ℝ} (ha : 0 < a)
    {B : Set (I → ℝ)} {c : I → Option T} {i : I} {s : T} (hB : ∀ f ∈ B, threshold s + a ≤ f i) :
    ¬ CenterShatters threshold a B (Function.update c i (some s)) := by
  intro hs
  obtain ⟨f, hf, h⟩ := hs (fun _ => false)
  have hh := h i s (Function.update_self _ _ _)
  simp [pm] at hh
  linarith [hB f hf]

set_option maxHeartbeats 1000000 in
/-- Each child center counts once in the parent and each common center yields one more distinct
    parent center. Positivity of the margin is needed for injectivity and disjointness. -/
theorem centers_superadd_of_split [Fintype I] [Fintype T]
    {threshold : T → ℝ} {a : ℝ} (ha : 0 < a) {A B H : Set (I → ℝ)}
    (hAH : A ⊆ H) (hBH : B ⊆ H)
    {i : I} {s : T}
    (hA : ∀ f ∈ A, f i ≤ threshold s - a) (hB : ∀ f ∈ B, threshold s + a ≤ f i) :
    (centers threshold a A).card + (centers threshold a B).card ≤ (centers threshold a H).card := by
  classical
  let CA := centers threshold a A
  let CB := centers threshold a B
  let CH := centers threshold a H
  let U := CA ∪ CB
  let C := CA ∩ CB
  let add (c : I → Option T) := Function.update c i (some s)
  let E := C.image add
  have hc_none (c : I → Option T) (hc : c ∈ C) : c i = none := by
    rcases Finset.mem_inter.mp hc with ⟨hl, hh⟩
    exact center_common_none ha hA hB (mem_centers.mp hl) (mem_centers.mp hh)
  have hInj : Set.InjOn add C := by
    intro c hc d hd heq
    funext j
    by_cases hj : j = i
    · subst j
      exact (hc_none c hc).trans (hc_none d hd).symm
    · have h := congrFun heq j
      simpa [add, Function.update_of_ne hj] using h
  have hE : E.card = C.card := Finset.card_image_of_injOn hInj
  have hdis : Disjoint U E := by
    apply Finset.disjoint_left.mpr
    intro u hu he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp hu with hl | hh
    · exact center_aug_not_left ha hA (mem_centers.mp hl)
    · exact center_aug_not_right ha hB (mem_centers.mp hh)
  have hsub : U ∪ E ⊆ CH := by
    intro u hu
    apply mem_centers.mpr
    rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hu with hl | hh
      · exact (mem_centers.mp hl).mono hAH
      · exact (mem_centers.mp hh).mono hBH
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_inter.mp hc with ⟨hl, hh⟩
      exact center_augment hAH hBH hA hB (mem_centers.mp hl) (mem_centers.mp hh)
  change CA.card + CB.card ≤ CH.card
  calc
    CA.card + CB.card = U.card + C.card := (Finset.card_union_add_card_inter _ _).symm
    _ = (U ∪ E).card := by rw [Finset.card_union_of_disjoint hdis, hE]
    _ ≤ CH.card := Finset.card_le_card hsub

/-- A separating tree built from allowed fixed-threshold splits, indexed by its number of leaves. -/
inductive SeparatingTree (threshold : T → ℝ) (a : ℝ) : Set (I → ℝ) → ℕ → Prop where
  | leaf {H} : H.Nonempty → SeparatingTree threshold a H 1
  | branch {H A B i s p q} : A ⊆ H → B ⊆ H →
      (∀ f ∈ A, f i ≤ threshold s - a) → (∀ f ∈ B, threshold s + a ≤ f i) →
      SeparatingTree threshold a A p → SeparatingTree threshold a B q →
      SeparatingTree threshold a H (p+q)

theorem SeparatingTree.leaves_le_centers [Fintype I] [Fintype T] {threshold : T → ℝ}
    {a : ℝ} (ha : 0 < a) {H : Set (I → ℝ)} {n : ℕ}
    (h : SeparatingTree threshold a H n) : n ≤ (centers threshold a H).card := by
  induction h with
  | leaf hne =>
    obtain ⟨f, hf⟩ := hne
    refine Finset.one_le_card.mpr ⟨fun _ => none, mem_centers.mpr (fun _ => ⟨f, hf, ?_⟩)⟩
    intro i t ht
    contradiction
  | branch hAH hBH hA hB hL hR ihL ihR =>
    exact (Nat.add_le_add ihL ihR).trans (centers_superadd_of_split ha hAH hBH hA hB)

theorem center_support_le_fat [Fintype I] {threshold : T → ℝ} {a : ℝ} {H : Set (I → ℝ)}
    (c : I → Option T) (hs : CenterShatters threshold a H c) :
    (((Finset.univ.filter (fun i : I => (c i).isSome)).card : ℕ) : ℕ∞) ≤ fat H a := by
  classical
  let S : Finset I := Finset.univ.filter fun i => (c i).isSome
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let i : Fin S.card → I := fun j => (e j).1
  have hi : Function.Injective i := fun j k h => e.injective (Subtype.ext h)
  have hsSome (j : Fin S.card) : (c (i j)).isSome := (Finset.mem_filter.mp (e j).2).2
  let t (j : Fin S.card) : T := (c (i j)).get (hsSome j)
  have ht (j : Fin S.card) : c (i j) = some (t j) := by simp [t]
  have hsh : GammaShatters H a i := by
    refine ⟨fun j => threshold (t j), fun b => ?_⟩
    obtain ⟨f, hf, hall⟩ := hs (Function.extend i b (fun _ => false))
    refine ⟨f, hf, fun j => ?_⟩
    simpa [hi.extend_apply] using hall (i j) (t j) (ht j)
  exact le_iSup_of_le S.card (le_iSup_of_le i (le_iSup_of_le hsh le_rfl))

#print axioms SeparatingTree.leaves_le_centers
#print axioms center_support_le_fat
end MinimaxATE.Covering
namespace MinimaxATE.Covering
open Set BartlettNN.Margin
open scoped ENat BigOperators
variable {I T : Type*}

noncomputable def centerGraph [Fintype I] [Fintype T] (c : I → Option T) : Finset (I × T) := by
  classical
  exact Finset.univ.filter fun p => c p.1 = some p.2

@[simp] theorem mem_centerGraph [Fintype I] [Fintype T] {c : I → Option T} {p : I × T} :
    p ∈ centerGraph c ↔ c p.1 = some p.2 := by classical simp [centerGraph]

theorem centerGraph_injective [Fintype I] [Fintype T] :
    Function.Injective (centerGraph : (I → Option T) → Finset (I × T)) := by
  intro c d h
  funext i
  have hh (t : T) : c i = some t ↔ d i = some t := by
    rw [← @mem_centerGraph I T _ _ c (i,t), ← @mem_centerGraph I T _ _ d (i,t), h]
  cases hc : c i with
  | none =>
    cases hd : d i with
    | none => rfl
    | some t => simpa [hc] using (hh t).mpr hd
  | some t => exact ((hh t).mp hc).symm

theorem centerGraph_card [Fintype I] [Fintype T] (c : I → Option T) :
    (centerGraph c).card = (Finset.univ.filter (fun i : I => (c i).isSome)).card := by
  classical
  have hI : Set.InjOn Prod.fst (centerGraph c : Set (I × T)) := by
    rintro ⟨i,t⟩ h₁ ⟨j,s⟩ h₂ h
    change i = j at h
    subst j
    have hh : some t = some s := (mem_centerGraph.mp (show (i,t) ∈ centerGraph c from h₁)).symm.trans
      (mem_centerGraph.mp (show (i,s) ∈ centerGraph c from h₂))
    have hts := Option.some.inj hh
    subst s
    rfl
  have heq : (centerGraph c).image Prod.fst = Finset.univ.filter (fun i : I => (c i).isSome) := by
    ext i
    simp only [Finset.mem_image, mem_centerGraph, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j,t⟩, h, rfl⟩
      simp [h]
    · intro hi
      let t := (c i).get hi
      exact ⟨(i,t), by simp [t], rfl⟩
  rw [← heq, Finset.card_image_of_injOn hI]

theorem centers_card_le_graph_count [Fintype I] [Fintype T]
    (threshold : T → ℝ) (a : ℝ) (H : Set (I → ℝ)) (d : ℕ) (hd : fat H a ≤ d) :
    (centers threshold a H).card ≤
      ∑ k ∈ Finset.range (d+1), (Fintype.card I * Fintype.card T).choose k := by
  classical
  let G := (centers threshold a H).image centerGraph
  let N := (Finset.range (d+1)).biUnion fun k => (Finset.univ : Finset (I × T)).powersetCard k
  have hs : G ⊆ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg
    have hcd := (center_support_le_fat c (mem_centers.mp hc)).trans hd
    rw [← centerGraph_card] at hcd
    have hdc : (centerGraph c).card ≤ d := by exact_mod_cast hcd
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hcard : G.card = (centers threshold a H).card := Finset.card_image_of_injective _ centerGraph_injective
  calc
    (centers threshold a H).card = G.card := hcard.symm
    _ ≤ N.card := Finset.card_le_card hs
    _ ≤ ∑ k ∈ Finset.range (d+1),
        ((Finset.univ : Finset (I × T)).powersetCard k).card := Finset.card_biUnion_le
    _ = _ := by simp [Fintype.card_prod]

theorem sqrt_split_from_skew {m p q : ℕ} {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β ≤ 1/2)
    (hp : (1-β) * m ≤ p) (hq : (β/2) * m ≤ q) :
    Real.sqrt m ≤ Real.sqrt p + Real.sqrt q := by
  have h₁ : 1-β ≤ Real.sqrt (1-β) := by
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    nlinarith only [mul_nonneg hb0 (show 0 ≤ 1-β by linarith)]
  have h₂ : β ≤ Real.sqrt (β/2) := by
    apply (Real.le_sqrt hb0 (by positivity)).mpr
    nlinarith only [mul_nonneg hb0 (show 0 ≤ 1/2-β by linarith)]
  have hp' := Real.sqrt_le_sqrt hp
  have hq' := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_mul (by linarith : 0 ≤ 1-β)] at hp'
  rw [Real.sqrt_mul (by positivity : 0 ≤ β/2)] at hq'
  calc
    Real.sqrt m = ((1-β)+β) * Real.sqrt m := by ring
    _ ≤ (Real.sqrt (1-β) + Real.sqrt (β/2)) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt p + Real.sqrt q := by rw [add_mul]; exact add_le_add hp' hq'

/-- The arithmetic condition used to create at least the square root of the class size in leaves. -/
def HasSplits (threshold : T → ℝ) (a : ℝ) (H : Finset (I → ℝ)) : Prop :=
  ∀ C ⊆ H, 2 ≤ C.card →
    ∃ (A B : Finset (I → ℝ)) (i : I) (s : T),
      A ⊆ C ∧ B ⊆ C ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ f ∈ A, f i ≤ threshold s - a) ∧ (∀ f ∈ B, threshold s + a ≤ f i) ∧
      Real.sqrt C.card ≤ Real.sqrt A.card + Real.sqrt B.card

set_option maxHeartbeats 1000000 in
theorem tree_from_splits {threshold : T → ℝ} {a : ℝ} (ha : 0 < a) {H : Finset (I → ℝ)}
    (hh : H.Nonempty) (hs : HasSplits threshold a H) :
    ∃ n : ℕ, Real.sqrt H.card ≤ n ∧ SeparatingTree threshold a (↑H : Set (I → ℝ)) n := by
  classical
  have aux (k : ℕ) (C : Finset (I → ℝ)) (hk : k = C.card) (hCH : C ⊆ H) (hC : C.Nonempty) :
      ∃ n : ℕ, Real.sqrt C.card ≤ n ∧ SeparatingTree threshold a (↑C : Set (I → ℝ)) n := by
    induction k using Nat.strong_induction_on generalizing C with
    | h k ih =>
      by_cases hsmall : C.card ≤ 1
      · refine ⟨1, ?_, SeparatingTree.leaf (by simpa using hC)⟩
        have hcast : (C.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
        simpa using Real.sqrt_le_sqrt hcast
      · obtain ⟨A,B,i,s,hAC,hBC,hA,hB,hAlo,hBhi,hroot⟩ := hs C hCH (by omega)
        have hdis : Disjoint A B := by
          apply Finset.disjoint_left.mpr
          intro f hf hg
          linarith [hAlo f hf, hBhi f hg]
        have hsum : A.card + B.card ≤ C.card := by
          rw [← Finset.card_union_of_disjoint hdis]
          exact Finset.card_le_card (Finset.union_subset hAC hBC)
        have hAp := hA.card_pos
        have hBp := hB.card_pos
        obtain ⟨p,hp,hpt⟩ := ih A.card (by omega) A rfl (hAC.trans hCH) hA
        obtain ⟨q,hq,hqt⟩ := ih B.card (by omega) B rfl (hBC.trans hCH) hB
        refine ⟨p+q, ?_, SeparatingTree.branch hAC hBC hAlo hBhi hpt hqt⟩
        push_cast
        exact hroot.trans (add_le_add hp hq)
  exact aux H.card H rfl (Finset.Subset.rfl) hh

theorem sqrt_card_le_center_count [Fintype I] [Fintype T]
    {threshold : T → ℝ} {a : ℝ} (ha : 0 < a) {H : Finset (I → ℝ)}
    (hh : H.Nonempty) (hs : HasSplits threshold a H) (d : ℕ) (hd : fat (↑H : Set (I → ℝ)) a ≤ d) :
    Real.sqrt H.card ≤
      (∑ k ∈ Finset.range (d+1), (Fintype.card I * Fintype.card T).choose k : ℕ) := by
  obtain ⟨n, hn, ht⟩ := tree_from_splits ha hh hs
  have h := (ht.leaves_le_centers ha).trans (centers_card_le_graph_count threshold a _ d hd)
  exact hn.trans (by exact_mod_cast h)

#print axioms centers_card_le_graph_count
#print axioms sqrt_card_le_center_count
end MinimaxATE.Covering
namespace MinimaxATE.Covering
open Set BartlettNN.Margin
open scoped ENat ENNReal BigOperators

variable {X : Type*}

noncomputable def empSq {m : ℕ} (S : Fin m → X) (f g : X → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, (f (S i) - g (S i))^2

theorem empSq_symm {m : ℕ} (S : Fin m → X) (f g : X → ℝ) :
    empSq S f g = empSq S g f := by
  unfold empSq
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

def Packing {m : ℕ} (S : Fin m → X) (r : ℝ) (H : Set (X → ℝ)) (F : Finset (X → ℝ)) : Prop :=
  (↑F : Set (X → ℝ)) ⊆ H ∧
  ∀ f ∈ F, ∀ g ∈ F, f ≠ g → r^2 < empSq S f g

/-- Inject every empirical-L2 packing into a finite grid. This is only an ambient-dimensional
    bound, used to justify the existence of a maximal finite packing for an arbitrary class. -/
theorem packing_card_le_grid {m : ℕ} (hm : 0 < m) (S : Fin m → X) {r : ℝ} (hr : 0 < r)
    {H : Set (X → ℝ)} (hH : ∀ h ∈ H, ∀ x, h x ∈ Icc (0:ℝ) 1)
    {F : Finset (X → ℝ)} (hf : Packing S r H F) :
    F.card ≤ (⌈1/r⌉₊ + 1)^m := by
  classical
  let L : ℕ := ⌈1/r⌉₊ + 1
  have hL (f : ↥F) (i : Fin m) : ⌊f.1 (S i) / r⌋₊ < L := by
    have h := hH f.1 (hf.1 f.2) (S i)
    have h₀ : 0 ≤ f.1 (S i) / r := div_nonneg h.1 hr.le
    have h₁ : f.1 (S i) / r ≤ 1/r := div_le_div_of_nonneg_right h.2 hr.le
    have hh : (⌊f.1 (S i) / r⌋₊ : ℝ) ≤ (⌈1/r⌉₊ : ℝ) :=
      (Nat.floor_le h₀).trans (h₁.trans (Nat.le_ceil _))
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)
  let code (f : ↥F) (i : Fin m) : Fin L := ⟨_, hL f i⟩
  have hcode : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    by_contra hne
    have hall (i : Fin m) : (f.1 (S i) - g.1 (S i))^2 ≤ r^2 := by
      have hh := congrArg Fin.val (congrFun he i)
      change ⌊f.1 (S i)/r⌋₊ = ⌊g.1 (S i)/r⌋₊ at hh
      have lf := Nat.floor_le (div_nonneg (hH f.1 (hf.1 f.2) (S i)).1 hr.le)
      have lg := Nat.floor_le (div_nonneg (hH g.1 (hf.1 g.2) (S i)).1 hr.le)
      have uf := Nat.lt_floor_add_one (f.1 (S i)/r)
      have ug := Nat.lt_floor_add_one (g.1 (S i)/r)
      rw [hh] at lf uf
      have hfg : f.1 (S i) - g.1 (S i) ≤ r := by
        have h : (f.1 (S i) - g.1 (S i)) / r ≤ 1 := by rw [sub_div]; linarith
        have h' := (div_le_iff₀ hr).mp h
        linarith
      have hgf : g.1 (S i) - f.1 (S i) ≤ r := by
        have h : (g.1 (S i) - f.1 (S i)) / r ≤ 1 := by rw [sub_div]; linarith
        have h' := (div_le_iff₀ hr).mp h
        linarith
      nlinarith only [mul_nonneg (show 0 ≤ r - (f.1 (S i) - g.1 (S i)) by linarith)
        (show 0 ≤ r + (f.1 (S i) - g.1 (S i)) by linarith)]
    have hsum : ∑ i, (f.1 (S i) - g.1 (S i))^2 ≤ (m : ℝ) * r^2 := by
      calc
        _ ≤ ∑ _ : Fin m, r^2 := Finset.sum_le_sum (fun i _ => hall i)
        _ = _ := by simp
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hdist : empSq S f.1 g.1 ≤ r^2 := by
      unfold empSq
      calc
        _ ≤ (1/(m:ℝ)) * ((m:ℝ)*r^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by field_simp
    exact (not_lt_of_ge hdist) (hf.2 f.1 f.2 g.1 g.2 hne)
  simpa [L] using (Fintype.card_le_of_injective code hcode)

theorem maximal_packing_covers {m : ℕ} (hm : 0 < m) (S : Fin m → X) {r : ℝ} (hr : 0 < r)
    (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, h x ∈ Icc (0:ℝ) 1) :
    ∃ V : Finset (X → ℝ), Packing S r H V ∧
      ∀ h ∈ H, ∃ v ∈ V, empSq S h v ≤ r^2 := by
  classical
  let b := (⌈1/r⌉₊ + 1)^m
  let existsOfSize (k : ℕ) := ∃ F : Finset (X → ℝ), Packing S r H F ∧ F.card = k
  have hzero : existsOfSize 0 := by refine ⟨∅, ?_, rfl⟩; simp [Packing]
  obtain ⟨V, hV, hVc⟩ := Nat.findGreatest_spec (P := existsOfSize) (Nat.zero_le b) hzero
  refine ⟨V, hV, fun h hh => ?_⟩
  by_contra! hcon
  have hn : h ∉ V := by
    intro hi
    have hself := hcon h hi
    have hzero' : empSq S h h = 0 := by simp [empSq]
    rw [hzero'] at hself
    exact (not_lt_of_ge (sq_nonneg r)) hself
  have hp : Packing S r H (insert h V) := by
    constructor
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hh
      · exact hV.1 hf
    · intro f hf g hg hne
      rcases Finset.mem_insert.mp hf with hf0 | hfv
      · subst f
        rcases Finset.mem_insert.mp hg with hg0 | hgv
        · exact (hne hg0.symm).elim
        · exact hcon g hgv
      · rcases Finset.mem_insert.mp hg with hg0 | hgv
        · subst g
          exact (empSq_symm S h f) ▸ hcon f hfv
        · exact hV.2 f hfv g hgv hne
  have hb : (insert h V).card ≤ b := packing_card_le_grid hm S hr hH hp
  have hle := Nat.le_findGreatest (P := existsOfSize) hb ⟨insert h V, hp, rfl⟩
  rw [← hVc, Finset.card_insert_of_notMem hn] at hle
  omega

/-- Converts any entropy bound proved for finite separated subclasses into the exact internal
    empirical-L2 cover shape used by Theorem 4.2 (with arbitrary bound parameter). -/
theorem cover_bound_of_packing_bound {m : ℕ} (hm : 0 < m) (S : Fin m → X) {s : ℝ} (hs : 0 < s)
    (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, h x ∈ Icc (0:ℝ) 1) (B : ℝ≥0∞)
    (hPack : ∀ V, Packing S (s/2) H V → ENNReal.ofReal (Real.log (V.card : ℝ)) ≤ B) :
    ∃ V : Finset (X → ℝ), (↑V : Set (X → ℝ)) ⊆ H ∧
      ENNReal.ofReal (Real.log (V.card : ℝ)) ≤ B ∧
      ∀ h ∈ H, ∃ v ∈ V, empSq S h v ≤ s^2 / 4 := by
  obtain ⟨V, hV, hcover⟩ := maximal_packing_covers hm S (by positivity : 0<s/2) H hH
  refine ⟨V, hV.1, hPack V hV, fun h hh => ?_⟩
  simpa only [show (s/2)^2 = s^2/4 by ring] using hcover h hh

#print axioms cover_bound_of_packing_bound
end MinimaxATE.Covering


open scoped BigOperators
namespace MinimaxATE.Covering

variable {J : Type*} [Fintype J]

noncomputable def tailCount (y : J → ℝ) (w : ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => w * (k : ℝ) < y j).card

theorem geometric_square_partial (N : ℕ) :
    (∑ k ∈ Finset.range N, (((k : ℝ) + 1)^2 / (2 : ℝ)^k)) =
      12 - (2*(N : ℝ)^2 + 8*N + 12) / (2 : ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 1500000 in
/-- If the strictly positive tail halves at each grid point, its positive squared moment
    is at most twelve squared grid widths times the number of positive values. -/
theorem sum_pos_sq_of_half_tails (y : J → ℝ) {w : ℝ} (hw : 0 < w)
    (ht : ∀ k, (tailCount y w (k+1) : ℝ) ≤ (tailCount y w k : ℝ)/2) :
    (∑ j : J, (max (y j) 0)^2) ≤ 12 * (tailCount y w 0 : ℝ) * w^2 := by
  classical
  let K := (Finset.univ : Finset J).sup fun j => ⌈y j / w⌉₊
  let g (j : J) (k : ℕ) : ℝ :=
    if w * (k : ℝ) < y j then (w*((k : ℝ)+1))^2 else 0
  have hg (j : J) (k : ℕ) : 0 ≤ g j k := by unfold g; split <;> positivity
  have hrow (j : J) : (max (y j) 0)^2 ≤ ∑ k ∈ Finset.range K, g j k := by
    by_cases hj : 0 < y j
    · have hpos : 0 < ⌈y j / w⌉₊ := Nat.ceil_pos.mpr (div_pos hj hw)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hkK : k < K := by
        have hKj : ⌈y j / w⌉₊ ≤ K := Finset.le_sup (f := fun j => ⌈y j/w⌉₊) (Finset.mem_univ _)
        omega
      have hlow : w * (k : ℝ) < y j := by
        have h := Nat.ceil_lt_add_one ((div_pos hj hw).le)
        rw [hk] at h
        push_cast at h
        have h' := (lt_div_iff₀ hw).mp (show (k : ℝ) < y j/w by linarith)
        simpa [mul_comm] using h'
      have hhigh : y j ≤ w*((k:ℝ)+1) := by
        have h := Nat.le_ceil (y j/w)
        rw [hk] at h
        push_cast at h
        simpa [mul_comm] using (div_le_iff₀ hw).mp h
      rw [max_eq_left hj.le]
      calc
        (y j)^2 ≤ g j k := by
          simp [g, hlow]
          gcongr
        _ ≤ _ := Finset.single_le_sum (fun k _ => hg j k) (Finset.mem_range.mpr hkK)
    · simpa [max_eq_right (le_of_not_gt hj)] using
        (Finset.sum_nonneg (s := Finset.range K) (f := g j) (fun k _ => hg j k))
  have hβ (k : ℕ) : (tailCount y w k : ℝ) ≤ (tailCount y w 0 : ℝ) / 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (tailCount y w k : ℝ)/2 := ht k
        _ ≤ ((tailCount y w 0 : ℝ)/2^k)/2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ, div_div]
  have hcol (k : ℕ) : (∑ j : J, g j k) = (tailCount y w k : ℝ) * (w*((k:ℝ)+1))^2 := by
    simp only [g, tailCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hseries : (∑ k ∈ Finset.range K, (((k : ℝ)+1)^2 / (2 : ℝ)^k)) ≤ 12 := by
    rw [geometric_square_partial]
    have hn : 0 ≤ (2*(K:ℝ)^2+8*K+12) / (2:ℝ)^K := by positivity
    linarith
  calc
    (∑ j : J, (max (y j) 0)^2) ≤ ∑ j : J, ∑ k ∈ Finset.range K, g j k :=
      Finset.sum_le_sum (fun j _ => hrow j)
    _ = ∑ k ∈ Finset.range K, (tailCount y w k : ℝ) * (w*((k:ℝ)+1))^2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hcol k
    _ ≤ ∑ k ∈ Finset.range K, ((tailCount y w 0 : ℝ)/2^k) * (w*((k:ℝ)+1))^2 :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hβ k) (sq_nonneg _))
    _ = ((tailCount y w 0 : ℝ)*w^2) *
        ∑ k ∈ Finset.range K, (((k : ℝ)+1)^2 / (2 : ℝ)^k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ((tailCount y w 0 : ℝ)*w^2)*12 := mul_le_mul_of_nonneg_left hseries (by positivity)
    _ = _ := by ring

#print axioms sum_pos_sq_of_half_tails
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open scoped BigOperators
variable {J : Type*} [Fintype J]

private theorem filter_comp_card (q : J → Prop) [DecidablePred q] :
    ((Finset.univ.filter q).card : ℝ) + ((Finset.univ.filter fun j => ¬q j).card : ℝ) =
      Fintype.card J := by
  exact_mod_cast by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J)) q

/-- A finite collection, with repeated values allowed, has a median with at most half of
    its indices strictly on either side. -/
theorem exists_finite_median [Nonempty J] (z : J → ℝ) :
    ∃ t : ℝ, ((Finset.univ.filter fun j => t < z j).card : ℝ) ≤ (Fintype.card J : ℝ)/2 ∧
      ((Finset.univ.filter fun j => z j < t).card : ℝ) ≤ (Fintype.card J : ℝ)/2 := by
  classical
  let values := (Finset.univ : Finset J).image z
  have hn : values.Nonempty := Finset.univ_nonempty.image _
  let good := values.filter fun t =>
    Fintype.card J ≤ 2*(Finset.univ.filter fun j => z j ≤ t).card
  have hgood : good.Nonempty := by
    refine ⟨values.max' hn, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hu : (Finset.univ.filter fun j : J => z j ≤ values.max' hn) = Finset.univ := by
      exact Finset.filter_true_of_mem (fun j hj => Finset.le_max' _ _ (Finset.mem_image_of_mem z hj))
    rw [hu, Finset.card_univ]
    omega
  let t := good.min' hgood
  have ht : t ∈ good := Finset.min'_mem _ _
  have htl : Fintype.card J ≤ 2*(Finset.univ.filter fun j => z j ≤ t).card :=
    (Finset.mem_filter.mp ht).2
  refine ⟨t, ?_, ?_⟩
  · have hh := filter_comp_card (fun j : J => z j ≤ t)
    simp only [not_le] at hh
    have h' : (Fintype.card J : ℝ) ≤ 2*((Finset.univ.filter fun j => z j ≤ t).card : ℝ) := by
      exact_mod_cast htl
    linarith
  · by_contra! h
    let below := (Finset.univ.filter fun j : J => z j < t)
    have hbelow : below.Nonempty := by
      have hh : (0 : ℝ) < below.card := lt_of_le_of_lt (by positivity) h
      exact Finset.card_pos.mp (by exact_mod_cast hh)
    let L := below.image z
    have hL : L.Nonempty := hbelow.image _
    let v := L.max' hL
    have hv : v ∈ L := Finset.max'_mem _ _
    have hvt : v < t := by
      obtain ⟨j,hj,hz⟩ := Finset.mem_image.mp hv
      exact hz ▸ (Finset.mem_filter.mp hj).2
    have hvvalues : v ∈ values := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
      rw [← hj]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hsub : below ⊆ Finset.univ.filter fun j : J => z j ≤ v := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' _ _ (Finset.mem_image_of_mem z hj)⟩
    have hc : below.card ≤ (Finset.univ.filter fun j : J => z j ≤ v).card :=
      Finset.card_le_card hsub
    have hc' : (below.card : ℝ) ≤ ((Finset.univ.filter fun j : J => z j ≤ v).card : ℝ) := by
      exact_mod_cast hc
    have hl : Fintype.card J ≤ 2*(Finset.univ.filter fun j : J => z j ≤ v).card := by
      exact_mod_cast (show (Fintype.card J : ℝ) ≤ 2*((Finset.univ.filter fun j : J => z j ≤ v).card : ℝ)
        by linarith)
    have hvg : v ∈ good := Finset.mem_filter.mpr ⟨hvvalues, hl⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hvg)) hvt

theorem tailCount_le_zero (y : J → ℝ) {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    tailCount y w k ≤ tailCount y w 0 := by
  classical
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, mul_zero] at hj ⊢
  exact (mul_nonneg hw (Nat.cast_nonneg k)).trans_lt hj

theorem sum_sq_about_median_of_halving (z : J → ℝ) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (h₁ : ((Finset.univ.filter fun j => t < z j).card : ℝ) ≤ (Fintype.card J : ℝ)/2)
    (h₂ : ((Finset.univ.filter fun j => z j < t).card : ℝ) ≤ (Fintype.card J : ℝ)/2)
    (ht : ∀ k, (tailCount (fun j => z j-t) w (k+1) : ℝ) ≤ (tailCount (fun j => z j-t) w k : ℝ)/2)
    (ht' : ∀ k, (tailCount (fun j => t-z j) w (k+1) : ℝ) ≤ (tailCount (fun j => t-z j) w k : ℝ)/2) :
    (∑ j : J, (z j-t)^2) ≤ 12 * (Fintype.card J : ℝ) * w^2 := by
  classical
  have hp := sum_pos_sq_of_half_tails (fun j => z j-t) hw ht
  have hm := sum_pos_sq_of_half_tails (fun j => t-z j) hw ht'
  simp only [tailCount, Nat.cast_zero, mul_zero, sub_pos] at hp hm
  have hsum : (∑ j : J, (z j-t)^2) =
      (∑ j : J, (max (z j-t) 0)^2) + (∑ j : J, (max (t-z j) 0)^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : t ≤ z j
    · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  rw [hsum]
  nlinarith only [hp, hm, mul_nonneg (sq_nonneg w) (show 0 ≤ (Fintype.card J : ℝ) / 2 -
    ((Finset.univ.filter fun j => t < z j).card : ℝ) by linarith),
    mul_nonneg (sq_nonneg w) (show 0 ≤ (Fintype.card J : ℝ) / 2 -
    ((Finset.univ.filter fun j => z j < t).card : ℝ) by linarith)]

#print axioms exists_finite_median
#print axioms sum_sq_about_median_of_halving
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open scoped BigOperators
variable {J : Type*} [Fintype J]

/-- A halt in geometric tail decay gives separated subsets with sufficient square-root mass
    to maintain the separating-tree induction. -/
theorem cut_from_large_tail [Nonempty J] (z : J → ℝ) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (ht : ((Finset.univ.filter fun j => t < z j).card : ℝ) ≤ (Fintype.card J : ℝ)/2)
    (k : ℕ)
    (hk : (tailCount (fun j => z j-t) w k : ℝ)/2 < tailCount (fun j => z j-t) w (k+1)) :
    ∃ (l : ℝ) (A B : Finset J), A.Nonempty ∧ B.Nonempty ∧
      (∀ j ∈ A, z j ≤ l) ∧ (∀ j ∈ B, l+w ≤ z j) ∧
      Real.sqrt (Fintype.card J) ≤ Real.sqrt A.card + Real.sqrt B.card := by
  classical
  let l := t + w*(k : ℝ)
  let A := Finset.univ.filter fun j => z j ≤ l
  let B := Finset.univ.filter fun j => l+w < z j
  let q := tailCount (fun j => z j-t) w k
  let N := Fintype.card J
  have hn : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hq : (q : ℝ) ≤ N/2 := by
    have hh := tailCount_le_zero (fun j => z j-t) hw.le k
    have hh' : (q : ℝ) ≤ tailCount (fun j => z j-t) w 0 := by exact_mod_cast hh
    simp only [tailCount, Nat.cast_zero, mul_zero, sub_pos] at hh'
    exact hh'.trans ht
  have hAc : (A.card : ℝ) + q = N := by
    have he : (Finset.univ.filter fun j => ¬z j ≤ l) = Finset.univ.filter
        (fun j => w * (k : ℝ) < z j-t) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, l]
      constructor <;> intro h <;> linarith
    have hh := filter_comp_card (fun j => z j ≤ l)
    rw [he] at hh
    exact hh
  have hBc : B.card = tailCount (fun j => z j-t) w (k+1) := by
    unfold B tailCount
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, l, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    constructor <;> intro h <;> linarith
  have hqB : (q : ℝ)/2 < B.card := by simpa only [hBc] using hk
  have hAp : (0 : ℝ) < A.card := by linarith
  have hBp : (0 : ℝ) < B.card := lt_of_le_of_lt (by positivity) hqB
  let β := (q : ℝ) / N
  have hb₀ : 0 ≤ β := by positivity
  have hb₁ : β ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have he : β * (N : ℝ) = q := div_mul_cancel₀ _ hn.ne'
  have hl : (1-β) * (N : ℝ) ≤ A.card := by rw [sub_mul, one_mul, he]; linarith
  have hu : (β/2) * (N : ℝ) ≤ B.card := by rw [div_mul_eq_mul_div, he]; exact hqB.le
  exact ⟨l, A, B, Finset.card_pos.mp (by exact_mod_cast hAp), Finset.card_pos.mp (by exact_mod_cast hBp),
    fun j hj => (Finset.mem_filter.mp hj).2, fun j hj => (Finset.mem_filter.mp hj).2.le,
    sqrt_split_from_skew hb₀ hb₁ hl hu⟩

theorem cut_from_large_squared_moment [Nonempty J] (z : J → ℝ) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (h₁ : ((Finset.univ.filter fun j => t < z j).card : ℝ) ≤ (Fintype.card J : ℝ)/2)
    (h₂ : ((Finset.univ.filter fun j => z j < t).card : ℝ) ≤ (Fintype.card J : ℝ)/2)
    (hm : 12 * (Fintype.card J : ℝ) * w^2 < ∑ j : J, (z j-t)^2) :
    ∃ (l : ℝ) (A B : Finset J), A.Nonempty ∧ B.Nonempty ∧
      (∀ j ∈ A, z j ≤ l) ∧ (∀ j ∈ B, l+w ≤ z j) ∧
      Real.sqrt (Fintype.card J) ≤ Real.sqrt A.card + Real.sqrt B.card := by
  by_cases hp : ∃ k, (tailCount (fun j => z j-t) w k : ℝ)/2 <
      tailCount (fun j => z j-t) w (k+1)
  · obtain ⟨k,hk⟩ := hp
    exact cut_from_large_tail z t hw h₁ k hk
  have hP (k : ℕ) : (tailCount (fun j => z j-t) w (k+1) : ℝ) ≤ (tailCount (fun j => z j-t) w k : ℝ)/2 :=
    le_of_not_gt (fun h => hp ⟨k,h⟩)
  have hm' : ∃ k, (tailCount (fun j => t-z j) w k : ℝ)/2 <
      tailCount (fun j => t-z j) w (k+1) := by
    by_contra hn
    have hM (k : ℕ) : (tailCount (fun j => t-z j) w (k+1) : ℝ) ≤ (tailCount (fun j => t-z j) w k : ℝ)/2 :=
      le_of_not_gt (fun h => hn ⟨k,h⟩)
    exact (not_lt_of_ge (sum_sq_about_median_of_halving z t hw h₁ h₂ hP hM)) hm
  obtain ⟨k,hk⟩ := hm'
  have hh (j : J) : -z j - -t = t-z j := by ring
  obtain ⟨l,A,B,hA,hB,hl,hu,hs⟩ := cut_from_large_tail (fun j => -z j) (-t) hw
    (by simpa only [neg_lt_neg_iff] using h₂) k (by simpa only [hh] using hk)
  exact ⟨-l-w, B, A, hB, hA, fun j hj => by linarith [hu j hj],
    fun j hj => by linarith [hl j hj], by simpa [add_comm] using hs⟩

#print axioms cut_from_large_squared_moment
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open scoped BigOperators

set_option maxHeartbeats 1500000 in
/-- Pairwise empirical-L2 separation forces a large squared moment in at least one coordinate,
    regardless of the centering values. This finite argument does not require independence
    infrastructure or any choice of distribution on the row labels. -/
theorem exists_column_large_moment {J I : Type*} [Fintype J] [Fintype I] [Nonempty I]
    (z : J → I → ℝ) (c : I → ℝ) {t : ℝ} (ht : 0 < t) (hn : 2 ≤ Fintype.card J)
    (hs : ∀ j k : J, j ≠ k → (Fintype.card I : ℝ)*t^2 ≤
      ∑ i : I, (z j i - z k i)^2) :
    ∃ i : I, 12*(Fintype.card J : ℝ)*(t/10)^2 < ∑ j : J, (z j i-c i)^2 := by
  classical
  by_contra! hsmall
  let n := Fintype.card J
  let m := Fintype.card I
  let D (j k : J) (i : I) := (z j i-z k i)^2
  let E (i : I) (j : J) := (z j i-c i)^2
  let x : ℝ := (n:ℝ)*(n:ℝ)*(m:ℝ)*t^2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hx : 0 < x := by unfold x; positivity
  have hlo (j : J) : ((n-1 : ℕ) : ℝ)*((m:ℝ)*t^2) ≤ ∑ k : J, ∑ i : I, D j k i := by
    calc
      _ = ∑ k ∈ (Finset.univ : Finset J).erase j, (m:ℝ)*t^2 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ _), n]
      _ ≤ ∑ k ∈ (Finset.univ : Finset J).erase j, ∑ i : I, D j k i :=
        Finset.sum_le_sum (fun k hk => hs j k (Finset.ne_of_mem_erase hk).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun k _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hlo' : x/2 ≤ ∑ j : J, ∑ k : J, ∑ i : I, D j k i := by
    have hhalf : (n:ℝ)/2 ≤ ((n-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      linarith
    calc
      _ = (n:ℝ)*((n:ℝ)/2*((m:ℝ)*t^2)) := by unfold x; ring
      _ ≤ (n:ℝ)*(((n-1 : ℕ) : ℝ)*((m:ℝ)*t^2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf (by positivity)) hn0.le
      _ = ∑ j : J, ((n-1 : ℕ) : ℝ)*((m:ℝ)*t^2) := by simp [n]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hlo j)
  have hu (i : I) : (∑ j : J, ∑ k : J, D j k i) ≤ 4*(n:ℝ)*∑ j : J, E i j := by
    calc
      _ ≤ ∑ j : J, ∑ k : J, (2*E i j + 2*E i k) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        unfold D E
        nlinarith only [sq_nonneg ((z j i-c i)+(z k i-c i))]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        unfold n
        ring
  have hcomm : (∑ j : J, ∑ k : J, ∑ i : I, D j k i) =
      ∑ i : I, ∑ j : J, ∑ k : J, D j k i := by
    calc
      _ = ∑ j : J, ∑ i : I, ∑ k : J, D j k i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hu' : (∑ i : I, ∑ j : J, ∑ k : J, D j k i) ≤ x*(12/25) := by
    calc
      _ ≤ ∑ i : I, 4*(n:ℝ)*∑ j : J, E i j := Finset.sum_le_sum (fun i _ => hu i)
      _ ≤ ∑ _ : I, 4*(n:ℝ)*(12*(n:ℝ)*(t/10)^2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsmall i) (by positivity))
      _ = _ := by simp [x,m]; ring
  rw [hcomm] at hlo'
  linarith

#print axioms exists_column_large_moment
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open Set BartlettNN.Margin
open scoped ENat BigOperators

noncomputable def gridThreshold (t : ℝ) (i : Fin (⌈1/(t/40)⌉₊+2)) : ℝ := (t/40)*(i.1 : ℝ)

set_option maxHeartbeats 1500000 in
/-- Uniformly bounded empirical-L2 separated vectors provide the fixed margin splits used in the
    center-counting argument. Thresholds come from a fixed finite grid independent of the class. -/
theorem packing_has_grid_splits {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (H : Finset (Fin m → ℝ)) (hH : ∀ f ∈ H, ∀ i, f i ∈ Icc (0:ℝ) 1)
    (hPack : ∀ f ∈ H, ∀ g ∈ H, f ≠ g → t^2 < empSq id f g) :
    HasSplits (gridThreshold t) (t/40) H := by
  classical
  intro C hCH hn
  obtain ⟨j₀,hj₀⟩ := Finset.card_pos.mp (by omega : 0<C.card)
  letI : Nonempty ↥C := ⟨⟨j₀,hj₀⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let z (j : ↥C) (i : Fin m) := j.1 i
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 2 ≤ Fintype.card ↥C := by simpa using hn
  have hsep (j k : ↥C) (hne : j ≠ k) : (Fintype.card (Fin m) : ℝ)*t^2 ≤
      ∑ i : Fin m, (z j i-z k i)^2 := by
    have hh := hPack j.1 (hCH j.2) k.1 (hCH k.2) (fun h => hne (Subtype.ext h))
    have hd : t^2 < (∑ i : Fin m, (z j i-z k i)^2) / (m:ℝ) := by
      simpa [empSq, z, div_eq_mul_inv, mul_comm] using hh
    simpa [mul_comm] using ((lt_div_iff₀ hmR).mp hd).le
  choose c hc using fun i : Fin m => exists_finite_median (fun j : ↥C => z j i)
  obtain ⟨i,hi⟩ := exists_column_large_moment z c ht hn' hsep
  have hr : 0 < t/10 := by positivity
  obtain ⟨l,L,U,hL,hU,hLlo,hUhi,hsqrt⟩ :=
    cut_from_large_squared_moment (fun j : ↥C => z j i) (c i) hr (hc i).1 (hc i).2 hi
  let A := L.image Subtype.val
  let B := U.image Subtype.val
  have hcA : A.card = L.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hcB : B.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hA : A ⊆ C := by
    intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact j.2
  have hB : B ⊆ C := by
    intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact j.2
  have hlo : 0 ≤ l := by
    obtain ⟨j,hj⟩ := hL
    exact ((hH j.1 (hCH j.2) i).1).trans (hLlo j hj)
  have hhi : l+t/10 ≤ 1 := by
    obtain ⟨j,hj⟩ := hU
    exact (hUhi j hj).trans (hH j.1 (hCH j.2) i).2
  let a := t/40
  have ha : 0 < a := by unfold a; positivity
  have ha' : 4*a = t/10 := by unfold a; ring
  let k := ⌈l/a⌉₊
  have hk : k ≤ ⌈1/a⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) ha.le)
  let s : Fin (⌈1/(t/40)⌉₊+2) := ⟨k+1, by change k+1 < ⌈1/a⌉₊+2; omega⟩
  have hthr : gridThreshold t s = a*((k:ℝ)+1) := by simp [gridThreshold, s, a]
  have hleft : l ≤ gridThreshold t s - a := by
    have h := (div_le_iff₀ ha).mp (Nat.le_ceil (l/a))
    change l ≤ (k:ℝ)*a at h
    rw [hthr]
    linarith only [h, show a*((k:ℝ)+1)-a=(k:ℝ)*a by ring]
  have hright : gridThreshold t s+a ≤ l+t/10 := by
    have h : (k:ℝ) < l/a+1 := Nat.ceil_lt_add_one (div_nonneg hlo ha.le)
    have h' := mul_lt_mul_of_pos_right h ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h'
    rw [hthr, ← ha']
    linarith only [h',ha, show a*((k:ℝ)+1)+a=(k:ℝ)*a+2*a by ring]
  refine ⟨A,B,i,s,hA,hB,hL.image _,hU.image _,?_,?_,?_⟩
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact (hLlo j hj).trans hleft
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact hright.trans (hUhi j hj)
  · simpa [hcA,hcB] using hsqrt

theorem finite_empirical_packing_bound {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (H : Finset (Fin m → ℝ)) (hne : H.Nonempty)
    (hH : ∀ f ∈ H, ∀ i, f i ∈ Icc (0:ℝ) 1)
    (hPack : ∀ f ∈ H, ∀ g ∈ H, f ≠ g → t^2 < empSq id f g)
    (d : ℕ) (hd : fat (↑H : Set (Fin m → ℝ)) (t/40) ≤ d) :
    Real.sqrt H.card ≤
      (∑ k ∈ Finset.range (d+1), (m * (⌈1/(t/40)⌉₊+2)).choose k : ℕ) := by
  have hs : 0 < t / 40 := by positivity
  simpa only [Fintype.card_fin] using
    (sqrt_card_le_center_count hs hne (packing_has_grid_splits hm ht H hH hPack) d hd)

#print axioms finite_empirical_packing_bound
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open scoped BigOperators

/-- Exponential envelope for the number of threshold graphs with support at most d. -/
theorem sum_choose_le_exp_pow (M d : ℕ) (hd : 0 < d) (hdM : d ≤ M) :
    (∑ k ∈ Finset.range (d+1), (M.choose k : ℝ)) ≤
      (Real.exp 1 * (M:ℝ) / (d:ℝ))^d := by
  let x : ℝ := (d:ℝ)/(M:ℝ)
  have hM : (0:ℝ) < M := by exact_mod_cast hd.trans_le hdM
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hxp : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast hdM)
  have hxd : x*(M:ℝ) = d := div_mul_cancel₀ _ hM.ne'
  have hg (k : ℕ) (hk : k ∈ Finset.range (d+1)) :
      x^d * (M.choose k : ℝ) ≤ x^k * (M.choose k : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hxp.le hx1 (by simpa using hk)) (by positivity)
  have hfull : (∑ k ∈ Finset.range (d+1), x^k * (M.choose k : ℝ)) ≤ (x+1)^M := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (Nat.add_le_add_right hdM 1)
    · intro k _ _
      positivity
  have hex : (x+1)^M ≤ Real.exp (d:ℝ) := by
    calc
      _ ≤ (Real.exp x)^M := pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp x) _
      _ = Real.exp (d:ℝ) := by rw [← Real.exp_nat_mul, mul_comm, hxd]
  have hprod : x^d * (∑ k ∈ Finset.range (d+1), (M.choose k : ℝ)) ≤ Real.exp (d:ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hg).trans (hfull.trans hex)
  have hdiv : (∑ k ∈ Finset.range (d+1), (M.choose k : ℝ)) ≤ Real.exp (d:ℝ)/x^d :=
    (le_div_iff₀ (pow_pos hxp d)).mpr (by simpa only [mul_comm] using hprod)
  calc
    _ ≤ Real.exp (d:ℝ)/x^d := hdiv
    _ = (Real.exp 1 * (M:ℝ) / (d:ℝ))^d := by
      have hh : Real.exp (d:ℝ) = (Real.exp 1)^d := by rw [← Real.exp_nat_mul, mul_one]
      rw [hh, ← div_pow]
      congr 1
      unfold x
      field_simp

#print axioms sum_choose_le_exp_pow
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

private noncomputable def uniformFin (m : ℕ) [Nonempty (Fin m)] : Measure (Fin m) :=
  (PMF.uniformOfFintype (Fin m)).toMeasure

private instance (m : ℕ) [Nonempty (Fin m)] : IsProbabilityMeasure (uniformFin m) := by
  unfold uniformFin
  infer_instance

private theorem integral_uniformFin {m : ℕ} [Nonempty (Fin m)] (d : Fin m → ℝ) :
    (∫ i, d i ∂uniformFin m) = (1/(m:ℝ))*∑ i, d i := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [uniformFin, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.uniformOfFintype_apply, smul_eq_mul, Finset.mul_sum]

private theorem diff_sq_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (a-b)^2 ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith only [mul_nonneg (show 0 ≤ 1 - (a-b) by linarith [ha.2,hb.1])
    (show 0 ≤ 1 + (a-b) by linarith [ha.1,hb.2])]

set_option maxHeartbeats 1500000 in
/-- Sampling k coordinates preserves any one separated pair, except for an explicitly bounded event. -/
theorem subsample_pair_failure {m k : ℕ} [Nonempty (Fin m)] (hk : 0 < k)
    (f g : Fin m → ℝ) (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    {t : ℝ} (hfg : t^2 ≤ empSq id f g) :
    (Measure.pi (fun _ : Fin k => uniformFin m))
      {u | empSq u f g ≤ (t/2)^2} ≤ ENNReal.ofReal (Real.exp (-(k:ℝ)*t^4/2)) := by
  let μ : Fin k → Measure (Fin m) := fun _ => uniformFin m
  let ν := Measure.pi μ
  let d (i : Fin m) := -(f i-g i)^2
  let δ := empSq id f g
  let F (i : Fin m) := d i + δ
  have hμ : (∫ i, d i ∂uniformFin m) = -δ := by
    rw [integral_uniformFin]
    simp [d,δ,empSq,Finset.sum_neg_distrib]
  have hsub : HasSubgaussianMGF F (1/4) (uniformFin m) := by
    have H := hasSubgaussianMGF_of_mem_Icc (X := d) (μ := uniformFin m)
      (a := -1) (b := 0)
      (measurable_of_countable d).aemeasurable
      (Filter.Eventually.of_forall fun i => by
        have h := diff_sq_mem_Icc (hf i) (hg i)
        exact ⟨by linarith [h.2], by linarith [h.1]⟩)
    rw [hμ] at H
    convert H using 1 <;> norm_num [F, sub_neg_eq_add, div_pow]
  have hInd : iIndepFun (fun (i : Fin k) (v : Fin k → Fin m) => F (v i)) ν :=
    iIndepFun_pi (μ := μ) (fun _ => hsub.aemeasurable)
  have hc (i : Fin k) : HasSubgaussianMGF (fun v : Fin k → Fin m => F (v i)) (1/4) ν := by
    have hmp := measurePreserving_eval (μ := μ) i
    have hsub' : HasSubgaussianMGF F (1/4) (μ i) := hsub
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsub')
  have hsum : HasSubgaussianMGF (fun v : Fin k → Fin m => ∑ i, F (v i))
      ((k:ℝ≥0)*(1/4)) ν := by
    convert HasSubgaussianMGF.sum_of_iIndepFun hInd (s := Finset.univ)
      (c := fun _ => (1/4:ℝ≥0)) (fun i _ => hc i) using 1
    simp
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  let r := (k:ℝ)*t^2/2
  have hT := hsum.measure_ge_le (show 0 ≤ r by dsimp [r]; positivity)
  have hex : -r^2/(2*↑((k:ℝ≥0)*(1/4))) = -(k:ℝ)*t^4/2 := by
    push_cast
    unfold r
    field_simp
    <;> ring
  rw [hex] at hT
  have hE : {v | empSq v f g ≤ (t/2)^2} ⊆ {v : Fin k → Fin m | r ≤ ∑ i, F (v i)} := by
    intro v hv
    have hv' : (∑ i : Fin k, (f (v i)-g (v i))^2) ≤ (k:ℝ)*(t^2/4) := by
      have he : (t/2)^2 = t^2/4 := by ring
      change empSq v f g ≤ (t/2)^2 at hv
      rw [he] at hv
      have hh : (∑ i : Fin k, (f (v i)-g (v i))^2)/(k:ℝ) ≤ t^2/4 := by
        simpa [empSq, div_eq_mul_inv, mul_comm] using hv
      simpa [mul_comm] using (div_le_iff₀ hkR).mp hh
    have hD : (k:ℝ)*t^2 ≤ (k:ℝ)*δ := mul_le_mul_of_nonneg_left hfg hkR.le
    change r ≤ ∑ i : Fin k, F (v i)
    simp only [F,d,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold r
    nlinarith only [hv',hD,mul_nonneg hkR.le (sq_nonneg t)]
  refine (measure_mono hE).trans ?_
  change ν {v : Fin k → Fin m | r ≤ ∑ i, F (v i)} ≤ _
  rw [← ofReal_measureReal (by finiteness : ν _ ≠ ⊤)]
  exact ENNReal.ofReal_le_ofReal hT

theorem exists_subsample {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (H : Finset (Fin m → ℝ)) (hH : ∀ f ∈ H, ∀ i, f i ∈ Icc (0:ℝ) 1)
    (t : ℝ) (hsep : ∀ f ∈ H, ∀ g ∈ H, f ≠ g → t^2 ≤ empSq id f g)
    (hsmall : (H.card : ℝ)^2 * Real.exp (-(k:ℝ)*t^4/2) < 1) :
    ∃ u : Fin k → Fin m, ∀ f ∈ H, ∀ g ∈ H, f ≠ g → (t/2)^2 < empSq u f g := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let ν := Measure.pi (fun _ : Fin k => uniformFin m)
  let bad (p : ↥H × ↥H) : Set (Fin k → Fin m) :=
    if p.1 = p.2 then ∅ else {u | empSq u p.1.1 p.2.1 ≤ (t/2)^2}
  let b := Real.exp (-(k:ℝ)*t^4/2)
  have hbad (p : ↥H × ↥H) : ν (bad p) ≤ ENNReal.ofReal b := by
    unfold bad
    split
    · simp
    · rename_i hne
      exact subsample_pair_failure hk _ _ (hH _ p.1.2) (hH _ p.2.2)
        (hsep _ p.1.2 _ p.2.2 (fun h => hne (Subtype.ext h)))
  have ht : ν (⋃ p, bad p) < 1 := by
    calc
      _ ≤ ∑ p, ν (bad p) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : ↥H × ↥H, ENNReal.ofReal b := Finset.sum_le_sum (fun p _ => hbad p)
      _ = ENNReal.ofReal ((H.card:ℝ)^2*b) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (H.card:ℝ)^2)]
        simp [Fintype.card_prod, nsmul_eq_mul, ENNReal.ofReal_pow, pow_two]
      _ < 1 := by exact ENNReal.ofReal_lt_one.mpr hsmall
  have he : ∃ u, u ∉ ⋃ p, bad p := by
    by_contra! h
    have hAll : (⋃ p, bad p) = univ := Set.eq_univ_of_forall h
    rw [hAll, measure_univ] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨u,hu⟩ := he
  refine ⟨u, fun f hf g hg hne => lt_of_not_ge ?_⟩
  intro hfg
  apply hu
  refine Set.mem_iUnion.mpr ⟨(⟨f,hf⟩,⟨g,hg⟩), ?_⟩
  have hh : (⟨f,hf⟩ : ↥H) ≠ ⟨g,hg⟩ := fun h => hne (congrArg Subtype.val h)
  simpa [bad, hh] using hfg

#print axioms exists_subsample
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open scoped BigOperators

private theorem log_two_lower : 1/2 ≤ Real.log 2 := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at hh ⊢
  exact hh

private theorem log_two_upper : Real.log 2 ≤ 1 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at hh ⊢
  exact hh

theorem choose_subsample_size (N : ℕ) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ k : ℕ, 0 < k ∧ (N:ℝ)^2 * Real.exp (-(k:ℝ)*t^4/2) < 1 ∧
      (k:ℝ)*((⌈1/((t/2)/40)⌉₊+2 : ℕ):ℝ) ≤ 1000*(Real.log (N:ℝ)+1)/t^5 := by
  have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by linarith
  let L := Real.log (N:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hp : (0:ℝ) < t^4 := by positivity
  let r := 8*(L+1)/t^4
  let k := ⌈r⌉₊
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 < k := Nat.ceil_pos.mpr hr
  have hk1 : r ≤ (k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ) < r+1 := Nat.ceil_lt_add_one hr.le
  have hex : (k:ℝ)*t^4 ≥ 8*(L+1) := (div_le_iff₀ hp).mp hk1
  refine ⟨k,hk,?_,?_⟩
  · have hh : (N:ℝ)^2 = Real.exp (2*L) := by
      rw [show 2*L = L+L by ring, Real.exp_add]
      change (N:ℝ)^2 = (Real.exp (Real.log (N:ℝ)))*(Real.exp (Real.log (N:ℝ)))
      rw [Real.exp_log hNp, pow_two]
    rw [hh, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  · have ht4 : t^4 ≤ 1 := pow_le_one₀ ht.le ht'.le
    have hk' : (k:ℝ) ≤ 9*(L+1)/t^4 := by
      apply (le_div_iff₀ hp).mpr
      have hh := (mul_lt_mul_of_pos_right hk2 hp).le
      have hR : r*t^4 = 8*(L+1) := div_mul_cancel₀ _ hp.ne'
      rw [add_mul, hR, one_mul] at hh
      linarith
    have hQ : 1/((t/2)/40) = 80/t := by field_simp [ht.ne'] <;> ring
    have hc : ((⌈1/((t/2)/40)⌉₊+2:ℕ):ℝ) ≤ 83/t := by
      rw [hQ, Nat.cast_add]
      have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (80:ℝ)/t)
      have hh : (3:ℝ) ≤ 3/t := (le_div_iff₀ ht).mpr (by linarith)
      rw [show (83:ℝ)/t = 80/t+3/t by ring]
      norm_num
      linarith
    calc
      _ ≤ (9*(L+1)/t^4)*(83/t) := mul_le_mul hk' hc (by positivity) (by positivity)
      _ = 747*(L+1)/t^5 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 1500000 in
theorem log_card_bound_from_sqrt (N M d : ℕ) (hN : 2 ≤ N) (hd : 0 < d) (hdM : d ≤ M)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hM : (M:ℝ) ≤ 1000*(Real.log (N:ℝ)+1)/t^5)
    (hroot : Real.sqrt (N:ℝ) ≤ (Real.exp 1 * (M:ℝ) / (d:ℝ))^d) :
    Real.log (N:ℝ) ≤ 100 * Real.log (8/t) * (d:ℝ) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hMp : 0 < (M:ℝ) := by exact_mod_cast (hd.trans_le hdM)
  let L := Real.log (N:ℝ)
  let x := L / (d:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg hNR
  have hx : 0 ≤ x := div_nonneg hL hdp.le
  have hxd : x*(d:ℝ)=L := div_mul_cancel₀ _ hdp.ne'
  have hex : x/2 ≤ 1+Real.log ((M:ℝ)/(d:ℝ)) := by
    have hh := Real.log_le_log (Real.sqrt_pos.mpr hNp) hroot
    rw [Real.log_sqrt hNp.le, Real.log_pow, mul_div_assoc,
      Real.log_mul (Real.exp_pos _).ne' (div_pos hMp hdp).ne', Real.log_exp] at hh
    change L/2 ≤ (d:ℝ)*(1+Real.log ((M:ℝ)/(d:ℝ))) at hh
    have h := (div_le_iff₀ hdp).mpr (show L/2 ≤ (1+Real.log ((M:ℝ)/(d:ℝ)))*(d:ℝ) by nlinarith only [hh])
    simpa [x, div_div, mul_comm] using h
  have hm' : (M:ℝ)/(d:ℝ) ≤ 1000*(x+1)/t^5 := by
    apply (div_le_iff₀ hdp).mpr
    have hdadd : L+1 ≤ (x+1)*(d:ℝ) := by rw [add_mul,hxd,one_mul]; linarith
    calc
      _ ≤ 1000*(L+1)/t^5 := hM
      _ ≤ 1000*((x+1)*(d:ℝ))/t^5 := by gcongr
      _ = _ := by ring
  have h1000 : Real.log 1000 ≤ 10 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<1000) (by norm_num : (1000:ℝ)≤2^10)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh.trans (by linarith only [log_two_upper])
  have hlogx : Real.log (x+1) ≤ x/4 + 2 := by
    have hp : 0 < x+1 := by linarith
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (x+1)/4)
    rw [Real.log_div hp.ne' (by norm_num : (4:ℝ)≠0)] at hh
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      push_cast
      linarith only [log_two_upper]
    linarith only [hh,h4]
  have hlogM := Real.log_le_log (div_pos hMp hdp) hm'
  have hlogR : Real.log (1000*(x+1)/t^5) = Real.log 1000 + Real.log (x+1) - 5*Real.log t := by
    rw [Real.log_div (by positivity : 1000*(x+1) ≠ 0) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hlogR] at hlogM
  have hlogt := Real.log_nonpos ht.le ht'.le
  have h8 : 3/2 ≤ Real.log 8 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    push_cast
    linarith only [log_two_lower]
  have hl : x ≤ 100 * Real.log (8/t) := by
    rw [Real.log_div (by norm_num) ht.ne']
    linarith only [hex,hlogM,h1000,hlogx,hlogt,h8]
  change L ≤ _
  rw [← hxd]
  exact mul_le_mul_of_nonneg_right hl hdp.le

#print axioms choose_subsample_size
#print axioms log_card_bound_from_sqrt
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open Set BartlettNN.Margin MinimaxATE.Learnability
open scoped ENat BigOperators

theorem fat_mono_class {X : Type*} {A B : Set (X → ℝ)} (hAB : A ⊆ B) (a : ℝ) :
    fat A a ≤ fat B a := by
  unfold fat
  refine iSup_le fun k => iSup_le fun x => iSup_le fun h => ?_
  have hB : GammaShatters B a x := by
    obtain ⟨r, hr⟩ := h
    refine ⟨r, fun b => ?_⟩
    obtain ⟨f,hf,hh⟩ := hr b
    exact ⟨f,hAB hf,hh⟩
  exact le_iSup_of_le k (le_iSup_of_le x (le_iSup_of_le hB le_rfl))

theorem fat_proj_le_fat {X I : Type*} (H : Set (X → ℝ)) (z : I → X) (a : ℝ) :
    fat (proj H z) a ≤ fat H a := by
  unfold fat
  refine iSup_le fun k => iSup_le fun x => iSup_le fun h => ?_
  have hH : GammaShatters H a (z ∘ x) := by
    obtain ⟨r,hr⟩ := h
    refine ⟨r, fun b => ?_⟩
    obtain ⟨_,⟨f,hf,rfl⟩,hh⟩ := hr b
    exact ⟨f,hf,hh⟩
  exact le_iSup_of_le k (le_iSup_of_le (z ∘ x) (le_iSup_of_le hH le_rfl))

theorem fat_le_card_domain {I : Type*} [Fintype I] (H : Set (I → ℝ)) {a : ℝ} (ha : 0 < a) :
    fat H a ≤ Fintype.card I := by
  classical
  unfold fat
  refine iSup_le fun k => iSup_le fun x => iSup_le fun hs => ?_
  have hinj : Function.Injective x := by
    intro i j hh
    by_contra hne
    obtain ⟨r,hr⟩ := hs
    obtain ⟨f,_,hf⟩ := hr (fun k => decide (k=i))
    obtain ⟨g,_,hg⟩ := hr (fun k => decide (k=j))
    have h₁ := hf i
    have h₂ := hf j
    have h₃ := hg i
    have h₄ := hg j
    simp [pm] at h₁ h₄
    simp [pm,Ne.symm hne] at h₂
    simp [pm,hne] at h₃
    rw [hh] at h₁ h₃
    linarith
  have hc := Fintype.card_le_of_injective x hinj
  exact_mod_cast (show k ≤ Fintype.card I by simpa using hc)

theorem projection_inj_on_packing {X : Type*} {m : ℕ} (S : Fin m → X) {t : ℝ}
    (H : Finset (X → ℝ)) (hsep : ∀ f ∈ H, ∀ g ∈ H, f ≠ g → t^2 < empSq S f g) :
    Set.InjOn (fun f : X → ℝ => f ∘ S) ↑H := by
  intro f hf g hg heq
  by_contra hne
  have hdist : empSq S f g = 0 := by
    unfold empSq
    have hh : ∑ i, (f (S i)-g (S i))^2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have h := congrFun heq i
      change f (S i) = g (S i) at h
      rw [h, sub_self]
      norm_num
    rw [hh,mul_zero]
  have h := hsep f hf g hg hne
  rw [hdist] at h
  exact (not_lt_of_ge (sq_nonneg t)) h

set_option maxHeartbeats 1500000 in
/-- Dimension-free entropy bound for a separated finite set of bounded vectors. -/
theorem vector_packing_entropy {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (H : Finset (Fin m → ℝ)) (hH : ∀ f ∈ H, ∀ i, f i ∈ Icc (0:ℝ) 1)
    (hPack : ∀ f ∈ H, ∀ g ∈ H, f ≠ g → t^2 < empSq id f g)
    (d₀ : ℕ) (hd₀ : fat (↑H : Set (Fin m → ℝ)) (t/80) ≤ d₀) :
    Real.log (H.card:ℝ) ≤ 100 * Real.log (8/t) * (d₀:ℝ) := by
  classical
  have hlog : 0 ≤ Real.log (8/t) :=
    Real.log_nonneg ((le_div_iff₀ ht).mpr (by linarith))
  by_cases hN : 2 ≤ H.card
  · obtain ⟨k,hk,hsmall,hsize⟩ := choose_subsample_size H.card hN ht ht'
    obtain ⟨u,hu⟩ := exists_subsample hm hk H hH t
      (fun f hf g hg hne => (hPack f hf g hg hne).le) hsmall
    let V := H.image (fun f => f ∘ u)
    have hCard : V.card = H.card :=
      Finset.card_image_of_injOn (projection_inj_on_packing u H hu)
    have hV : V.Nonempty := Finset.card_pos.mp (hCard ▸ (by omega : 0 < H.card))
    have hVr (f : Fin k → ℝ) (hf : f ∈ V) (i : Fin k) : f i ∈ Icc (0:ℝ) 1 := by
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact hH g hg (u i)
    have hVsep (f : Fin k → ℝ) (hf : f ∈ V) (g : Fin k → ℝ) (hg : g ∈ V) (hne : f ≠ g) :
        (t/2)^2 < empSq id f g := by
      obtain ⟨f',hf',rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp hg
      exact hu f' hf' g' hg' (fun h => hne (congrArg (fun x => x ∘ u) h))
    let a := (t/2)/40
    have ha : 0 < a := by unfold a; positivity
    have ha' : a = t/80 := by unfold a; ring
    let D := fat (↑V : Set (Fin k → ℝ)) a
    have hDk : D ≤ k := by simpa using fat_le_card_domain (↑V : Set (Fin k → ℝ)) ha
    have hDtop : D ≠ ⊤ := ne_of_lt (hDk.trans_lt (ENat.natCast_lt_top k))
    let d := D.toNat
    have hdD : (d:ℕ∞) = D := ENat.natCast_toNat hDtop
    have hdk : d ≤ k := by rw [← hdD] at hDk; exact_mod_cast hDk
    have hdD0 : D ≤ d₀ := by
      have hsub : (↑V : Set (Fin k → ℝ)) ⊆ proj (↑H : Set (Fin m → ℝ)) u := by
        intro f hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        exact ⟨g,hg,rfl⟩
      have h1 := (fat_mono_class hsub a).trans (fat_proj_le_fat (↑H : Set (Fin m → ℝ)) u a)
      change fat (↑V : Set (Fin k → ℝ)) a ≤ (d₀ : ℕ∞)
      rw [ha'] at h1 ⊢
      exact h1.trans hd₀
    have hd0 : d ≤ d₀ := by rw [← hdD] at hdD0; exact_mod_cast hdD0
    let M := k*(⌈1/((t/2)/40)⌉₊+2)
    have hcount : Real.sqrt V.card ≤ (∑ j ∈ Finset.range (d+1), M.choose j : ℕ) :=
      finite_empirical_packing_bound hk (by positivity : 0<t/2) V hV hVr hVsep
        d (le_of_eq hdD.symm)
    have hd : 0 < d := by
      by_contra! h
      have hh : d = 0 := Nat.eq_zero_of_le_zero h
      rw [hh] at hcount
      have hf : Real.sqrt (V.card:ℝ) ≤ 1 := by simpa using hcount
      have he : (V.card:ℝ) ≤ 1 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (V.card:ℝ)) hf 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        norm_num at hsq
        exact_mod_cast hsq
      have hNR : (2:ℝ) ≤ V.card := by rw [hCard]; exact_mod_cast hN
      linarith
    have hdM : d ≤ M := hdk.trans (Nat.le_mul_of_pos_right _ (by simp))
    have hsqrt : Real.sqrt (H.card:ℝ) ≤ (Real.exp 1 * (M:ℝ) / (d:ℝ))^d := by
      rw [← hCard]
      exact hcount.trans (by simpa using sum_choose_le_exp_pow M d hd hdM)
    have hM : (M:ℝ) ≤ 1000*(Real.log (H.card:ℝ)+1)/t^5 := by simpa [M] using hsize
    exact (log_card_bound_from_sqrt H.card M d hN hd hdM ht ht' hM hsqrt).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd0) (by positivity))
  · have H0 : H.card = 0 ∨ H.card = 1 := by omega
    rcases H0 with h | h <;> rw [h] <;> simp [hlog] <;> positivity

#print axioms vector_packing_entropy
end MinimaxATE.Covering

namespace MinimaxATE.Covering
open Set BartlettNN.Margin MinimaxATE.Learnability
open scoped ENat ENNReal BigOperators

set_option maxHeartbeats 1500000 in
theorem packing_log_bound_for_sample {X : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → X)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, h x ∈ Icc (0:ℝ) 1)
    (V : Finset (X → ℝ)) (hV : Packing S (s/2) H V) :
    ENNReal.ofReal (Real.log (V.card:ℝ)) ≤
      ENNReal.ofReal (200 * Real.log (8/s)) * (fat (proj H S) ((1/160:ℝ)*s) : ℝ≥0∞) := by
  classical
  let W := V.image (fun f => f ∘ S)
  have hc : W.card = V.card := Finset.card_image_of_injOn (projection_inj_on_packing S V hV.2)
  have hr (f : Fin m → ℝ) (hf : f ∈ W) (i : Fin m) : f i ∈ Icc (0:ℝ) 1 := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact hH g (hV.1 hg) (S i)
  have hsep (f : Fin m → ℝ) (hf : f ∈ W) (g : Fin m → ℝ) (hg : g ∈ W) (hne : f ≠ g) :
      (s/2)^2 < empSq id f g := by
    obtain ⟨f',hf',rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp hg
    exact hV.2 f' hf' g' hg' (fun h => hne (congrArg (fun x => x ∘ S) h))
  let a := (1/160:ℝ)*s
  have ha : 0 < a := by unfold a; positivity
  have ha' : (s/2)/80 = a := by unfold a; ring
  let D := fat (proj H S) a
  have hDf : D ≠ ⊤ := ne_of_lt ((fat_le_card_domain (proj H S) ha).trans_lt (ENat.natCast_lt_top (Fintype.card (Fin m))))
  let d := D.toNat
  have hd : (d:ℕ∞) = D := ENat.natCast_toNat hDf
  have hsub : (↑W : Set (Fin m → ℝ)) ⊆ proj H S := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨g,hV.1 hg,rfl⟩
  have hd0 : fat (↑W : Set (Fin m → ℝ)) ((s/2)/80) ≤ d := by
    rw [ha', hd]
    exact fat_mono_class hsub a
  have hlog := vector_packing_entropy hm (by positivity : 0<s/2) (by linarith : s/2<1)
    W hr hsep d hd0
  rw [hc] at hlog
  have hr8 : (2:ℝ) ≤ 8/s := (le_div_iff₀ hs).mpr (by linarith)
  have hlog8 : 0 ≤ Real.log (8/s) := Real.log_nonneg (by linarith)
  have hcomparison : Real.log (8/(s/2)) ≤ 2*Real.log (8/s) := by
    rw [show (8:ℝ)/(s/2) = 2*(8/s) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hr8]
  have hreal : Real.log (V.card:ℝ) ≤ 200 * Real.log (8/s) * (d:ℝ) := by
    refine hlog.trans ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomparison (by norm_num : (0:ℝ)≤100)) (Nat.cast_nonneg d)
    linarith only [h]
  change ENNReal.ofReal (Real.log (V.card:ℝ)) ≤ ENNReal.ofReal (200*Real.log (8/s)) * (D:ℝ≥0∞)
  rw [← hd]
  have hnon : 0 ≤ (200:ℝ)*Real.log (8/s) := mul_nonneg (by norm_num) hlog8
  have hh := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul hnon, ENNReal.ofReal_natCast] at hh
  simpa using hh

#print axioms packing_log_bound_for_sample
end MinimaxATE.Covering

open BartlettNN.Margin MinimaxATE.Learnability MinimaxATE.Covering
open scoped ENNReal BigOperators

universe u

set_option maxHeartbeats 1500000 in
theorem solution : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (X : Type u) (H : Set (X → ℝ)), (∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (m : ℕ), 0 < m → ∀ (S : Fin m → X) (s : ℝ), 0 < s → s < 1 →
      ∃ V : Finset (X → ℝ), (↑V : Set (X → ℝ)) ⊆ H ∧
        ENNReal.ofReal (Real.log (V.card : ℝ)) ≤
          ENNReal.ofReal (C * Real.log (8 / s)) * (fat (proj H S) (κ * s) : ENNReal) ∧
        ∀ h ∈ H, ∃ h' ∈ V, (1 / (m : ℝ)) * ∑ i, (h (S i) - h' (S i)) ^ 2 ≤ s ^ 2 / 4 := by
  refine ⟨1/160,200,by norm_num,by norm_num,fun X H hH m hm S s hs hs1 => ?_⟩
  exact cover_bound_of_packing_bound hm S hs H hH _ fun V hV =>
    packing_log_bound_for_sample hm S hs hs1 H hH V hV

#print axioms solution
