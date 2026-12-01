-- Prove2me | solution 1 for OpenProblems.QEDE223.claim
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T02:55:54.857866+00:00
-- url     : https://prove2.me/submissions/13f86e33-e6a0-41ba-9548-cdd16ce5d33b

import Definitions.hex_06.hex_19.Def_QED_E223
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

namespace SudokuResolution

/-- A proof trace with semantic labels. The labels of an inference are
contained in the union of the labels of its earlier premises. -/
theorem middleLine {α β : Type*} [DecidableEq β] (lines : List α)
    (labels : α → Finset β) (mass : Finset β) (hpositive : 0 < mass.card)
    (htrace : ∀ i : Fin lines.length, 3 * (labels (lines.get i)).card < mass.card ∨
      ∃ j k : Fin lines.length, j < i ∧ k < i ∧
        labels (lines.get i) ⊆ labels (lines.get j) ∪ labels (lines.get k))
    (hfull : ∃ i : Fin lines.length, labels (lines.get i) = mass) :
    ∃ i : Fin lines.length,
      mass.card ≤ 3 * (labels (lines.get i)).card ∧
      3 * (labels (lines.get i)).card ≤ 2 * mass.card := by
  classical
  let large (n : ℕ) : Prop :=
    ∃ h : n < lines.length, mass.card ≤ 3 * (labels (lines.get ⟨n,h⟩)).card
  have hex : ∃ n, large n := by
    obtain ⟨i,hi⟩ := hfull
    exact ⟨i.val,i.isLt,by rw [show (⟨i.val,i.isLt⟩ : Fin lines.length) = i from rfl,hi]; omega⟩
  let n := Nat.find hex
  obtain ⟨hn,hs⟩ := Nat.find_spec hex
  let i : Fin lines.length := ⟨n,hn⟩
  refine ⟨i,hs,?_⟩
  rcases htrace i with hsmall | ⟨j,k,hj,hk,hsub⟩
  · omega
  · have hj' : 3 * (labels (lines.get j)).card < mass.card := by
      by_contra! h
      exact Nat.find_min hex (show j.val < n from hj) ⟨j.isLt,h⟩
    have hk' : 3 * (labels (lines.get k)).card < mass.card := by
      by_contra! h
      exact Nat.find_min hex (show k.val < n from hk) ⟨k.isLt,h⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

/-- Under any evaluation, falsifying an exact resolvent falsifies a parent. -/
theorem falseParent {V : Type*} [DecidableEq V]
    (assignment : V → Bool) (A B : Finset (V × Bool)) (x : V)
    (h : ∀ l ∈ A.erase (x,true) ∪ B.erase (x,false), assignment l.1 ≠ l.2) :
    (∀ l ∈ A, assignment l.1 ≠ l.2) ∨ (∀ l ∈ B, assignment l.1 ≠ l.2) := by
  cases hx : assignment x with
  | false =>
    left
    intro l hl
    by_cases he : l = (x,true)
    · subst l
      simp [hx]
    · exact h l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,hl⟩))
  | true =>
    right
    intro l hl
    by_cases he : l = (x,false)
    · subst l
      simp [hx]
    · exact h l (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hl⟩))

/-- If every remaining line has many successful choices, one choice covers a
proportional share of all remaining lines. -/
theorem averageStep {α β : Type*} [DecidableEq α] [DecidableEq β]
    (remaining : Finset α) (choices : Finset β) (hchoices : choices.Nonempty)
    (covers : α → β → Prop) [∀ a b, Decidable (covers a b)] (denom : ℕ)
    (hdensity : ∀ a ∈ remaining,
      choices.card ≤ denom * (choices.filter (covers a)).card) :
    ∃ b ∈ choices,
      remaining.card ≤ denom * (remaining.filter fun a => covers a b).card := by
  classical
  by_contra! hfailure
  have hrows : (∑ _a ∈ remaining, choices.card) ≤
      ∑ a ∈ remaining, denom * (choices.filter (covers a)).card :=
    Finset.sum_le_sum hdensity
  have hcols : (∑ b ∈ choices, denom * (remaining.filter fun a => covers a b).card) <
      ∑ _b ∈ choices, remaining.card := by
    apply Finset.sum_lt_sum
    · exact fun b hb => (hfailure b hb).le
    · obtain ⟨b,hb⟩ := hchoices
      exact ⟨b,hb,hfailure b hb⟩
  have hdouble :
      (∑ a ∈ remaining, denom * (choices.filter (covers a)).card) =
      ∑ b ∈ choices, denom * (remaining.filter fun a => covers a b).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hdouble] at hrows
  have hz := hrows.trans_lt hcols
  simp only [Finset.sum_const, nsmul_eq_mul] at hz
  exact (not_lt_of_ge (Nat.le_of_eq (Nat.mul_comm _ _))) hz

/-- Repeated proportional elimination forces an exponential initial count
if a line must remain after the final step. -/
theorem eliminationBound {State : Type*} (mass : State → ℕ) (valid : ℕ → State → Prop)
    (divisor : ℕ) (start : State) (steps : ℕ) (hstart : valid 0 start)
    (hstep : ∀ i < steps, ∀ s, valid i s →
      ∃ s', valid (i+1) s' ∧ divisor * mass s' ≤ (divisor-1) * mass s)
    (hremain : ∀ s, valid steps s → 0 < mass s) :
    divisor^steps ≤ (divisor-1)^steps * mass start := by
  have hex (k : ℕ) (hk : k ≤ steps) :
      ∃ s, valid k s ∧ divisor^k * mass s ≤ (divisor-1)^k * mass start := by
    induction k with
    | zero => exact ⟨start,hstart,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs,hm⟩ := ih (by omega)
      obtain ⟨s',hs',hm'⟩ := hstep k (by omega) s hs
      refine ⟨s',hs',?_⟩
      calc
        divisor^(k+1) * mass s' = divisor^k * (divisor * mass s') := by
          rw [pow_succ,Nat.mul_assoc]
        _ ≤ divisor^k * ((divisor-1) * mass s) := Nat.mul_le_mul_left _ hm'
        _ = (divisor-1) * (divisor^k * mass s) := by
          rw [← Nat.mul_assoc,Nat.mul_comm (divisor^k),Nat.mul_assoc]
        _ ≤ (divisor-1) * ((divisor-1)^k * mass start) := Nat.mul_le_mul_left _ hm
        _ = (divisor-1)^(k+1) * mass start := by
          rw [← Nat.mul_assoc,Nat.mul_comm (divisor-1),← pow_succ]
  obtain ⟨s,hs,hbound⟩ := hex steps le_rfl
  have hnonzero : divisor^steps ≤ divisor^steps * mass s := by
    simpa using Nat.mul_le_mul_left (divisor^steps) (hremain s hs)
  exact hnonzero.trans hbound

end SudokuResolution

namespace SudokuResolution

/-- A critical assignment covers all holes injectively. Its true variables
are precisely the edges of the embedding. -/
def matchingBit {P H : Type*} [DecidableEq P] (e : H ↪ P) (x : P × H) : Bool :=
  decide (e x.2 = x.1)

def missing {P H : Type*} [Fintype H] [Fintype P] [DecidableEq P] (e : H ↪ P) : Finset P :=
  Finset.univ \ Finset.univ.image e

theorem mem_missing {P H : Type*} [Fintype H] [Fintype P] [DecidableEq P]
    (e : H ↪ P) (p : P) : p ∈ missing e ↔ ∀ h, e h ≠ p := by
  simp [missing,Finset.mem_image,not_exists]

theorem missing_card {P H : Type*} [Fintype H] [Fintype P] [DecidableEq P]
    (e : H ↪ P) : (missing e).card = Fintype.card P - Fintype.card H := by
  rw [missing, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_image_of_injective _ e.injective, Finset.card_univ,Finset.card_univ]

/-- Fill the currently unmatched pigeon `p` in hole `h`, unmatching
its previous occupant. -/
def swapMissing {P H : Type*} [DecidableEq P] (e : H ↪ P) (p : P) (h : H) : H ↪ P :=
  e.trans (Equiv.swap p (e h)).toEmbedding

theorem swapMissing_apply {P H : Type*} [DecidableEq P] [DecidableEq H]
    (e : H ↪ P) (p : P) (h : H) (hp : ∀ j, e j ≠ p) (j : H) :
    swapMissing e p h j = if j = h then p else e j := by
  by_cases hj : j=h
  · subst j
    simp [swapMissing]
  · have hh : e j ≠ e h := fun he => hj (e.injective he)
    simp [swapMissing,hj,Equiv.swap_apply_of_ne_of_ne (hp j) hh]

theorem swapMissing_set {P H : Type*} [Fintype H] [Fintype P]
    [DecidableEq P] [DecidableEq H] (e : H ↪ P) (p : P) (h : H)
    (hp : p ∈ missing e) :
    missing (swapMissing e p h) = insert (e h) ((missing e).erase p) := by
  have hm := (mem_missing e p).mp hp
  ext q
  simp only [mem_missing, Finset.mem_insert, Finset.mem_erase,swapMissing_apply e p h hm]
  constructor
  · intro hn
    by_cases hq : q = e h
    · exact Or.inl hq
    · refine Or.inr ⟨?_,?_⟩
      · exact Ne.symm (by simpa using hn h)
      · intro j
        by_cases hj : j=h
        · simpa [hj] using Ne.symm hq
        · simpa [hj] using hn j
  · rintro (rfl | ⟨hq,hall⟩) j
    · by_cases hj : j=h
      · simp [hj,Ne.symm (hm h)]
      · simpa [hj] using (fun he => hj (e.injective he) : e j ≠ e h)
    · by_cases hj : j=h
      · simpa [hj] using Ne.symm hq
      · simpa [hj] using hall j

/-- Swapping a missing pigeon with the occupant of a hole can make a
clause true only through one of two changed literals. -/
theorem clause_swap_witness {P H : Type*} [DecidableEq P] [DecidableEq H]
    (e : H ↪ P) (p : P) (h : H) (hp : ∀ j, e j ≠ p)
    (C : Finset ((P × H) × Bool))
    (hf : ∀ l ∈ C, matchingBit e l.1 ≠ l.2)
    (ht : ∃ l ∈ C, matchingBit (swapMissing e p h) l.1 = l.2) :
    ((p,h),true) ∈ C ∨ ((e h,h),false) ∈ C := by
  obtain ⟨⟨⟨q,j⟩,s⟩,hl,hs⟩ := ht
  have hold := hf ((q,j),s) hl
  change decide (e j = q) ≠ s at hold
  change decide (swapMissing e p h j = q) = s at hs
  rw [swapMissing_apply e p h hp] at hs
  by_cases hj : j=h
  · subst j
    cases s
    · right
      have hq : e h = q := by
        simpa only [Bool.not_eq_false,decide_eq_true_eq] using hold
      rwa [hq]
    · left
      have hq : p = q := of_decide_eq_true (by simpa using hs)
      rwa [hq]
  · rw [if_neg hj] at hs
    exact (hold hs).elim

structure PartialMatching (P H : Type*) where
  domain : Finset H
  placed : {h : H // h ∈ domain} ↪ P

namespace PartialMatching

variable {P H : Type*} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]

def occupied (M : PartialMatching P H) : Finset P :=
  Finset.univ.image M.placed

@[simp] theorem occupied_card (M : PartialMatching P H) :
    M.occupied.card = M.domain.card := by
  rw [occupied,Finset.card_image_of_injective _ M.placed.injective,Finset.card_univ,
    Fintype.card_coe]

def agrees (M : PartialMatching P H) (e : H ↪ P) : Prop :=
  ∀ h : {h : H // h ∈ M.domain}, e h.val = M.placed h

theorem mem_occupied_iff (M : PartialMatching P H) (p : P) :
    p ∈ M.occupied ↔ ∃ h : {h : H // h ∈ M.domain}, M.placed h = p := by
  simp [occupied,Finset.mem_image]

theorem missing_disjoint (M : PartialMatching P H) (e : H ↪ P) (he : M.agrees e) :
    Disjoint (missing e) M.occupied := by
  rw [Finset.disjoint_left]
  intro p hmiss hocc
  obtain ⟨h,hh⟩ := (M.mem_occupied_iff p).mp hocc
  exact ((mem_missing e p).mp hmiss) h.val ((he h).trans hh)

theorem realize_missing (M : PartialMatching P H) (X : Finset P)
    (hX : Disjoint X M.occupied) (hcard : X.card + Fintype.card H = Fintype.card P) :
    ∃ e : H ↪ P, M.agrees e ∧ missing e = X := by
  classical
  let U := (Finset.univ \ M.domain : Finset H)
  let V := (Finset.univ \ (X ∪ M.occupied) : Finset P)
  have hcU : U.card = Fintype.card H - M.domain.card := by
    simp [U,Finset.card_sdiff]
  have hcV : V.card = Fintype.card P - (X.card + M.domain.card) := by
    simp [V,Finset.card_sdiff,Finset.card_union_of_disjoint hX]
  let E : U ≃ V := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]
    omega)
  let f (h : H) : P :=
    if hd : h ∈ M.domain then M.placed ⟨h,hd⟩
    else (E ⟨h,by simp [U,hd]⟩).val
  have hf₁ (h : H) (hd : h ∈ M.domain) : f h = M.placed ⟨h,hd⟩ := by
    simp [f,hd]
  have hf₂ (h : H) (hd : h ∉ M.domain) :
      f h = (E ⟨h,by simp [U,hd]⟩).val := by
    simp [f,hd]
  have hf₁mem (h : H) (hd : h ∈ M.domain) : f h ∈ M.occupied := by
    exact (M.mem_occupied_iff _).mpr ⟨⟨h,hd⟩,(hf₁ h hd).symm⟩
  have hf₂mem (h : H) (hd : h ∉ M.domain) : f h ∈ V := by
    rw [hf₂ h hd]
    exact (E ⟨h,by simp [U,hd]⟩).property
  have hnot (p : P) (hv : p ∈ V) : p ∉ X ∧ p ∉ M.occupied := by
    simpa [V] using hv
  have hinj : Function.Injective f := by
    intro h j hj
    by_cases hh : h ∈ M.domain <;> by_cases hjd : j ∈ M.domain
    · rw [hf₁ h hh,hf₁ j hjd] at hj
      exact congrArg Subtype.val (M.placed.injective hj)
    · exact ((hnot _ (hf₂mem j hjd)).2 (hj ▸ hf₁mem h hh)).elim
    · exact ((hnot _ (hf₂mem h hh)).2 (hj.symm ▸ hf₁mem j hjd)).elim
    · rw [hf₂ h hh,hf₂ j hjd] at hj
      exact congrArg Subtype.val (E.injective (Subtype.ext hj))
  let e : H ↪ P := ⟨f,hinj⟩
  refine ⟨e,fun h => hf₁ h.val h.property,?_⟩
  ext p
  rw [mem_missing]
  constructor
  · intro hm
    by_contra hp
    by_cases hocc : p ∈ M.occupied
    · obtain ⟨h,hh⟩ := (M.mem_occupied_iff p).mp hocc
      exact hm h.val ((hf₁ h.val h.property).trans hh)
    · have hpv : p ∈ V := by simp [V,hp,hocc]
      obtain ⟨h,hh⟩ := E.surjective ⟨p,hpv⟩
      have hhdom : h.val ∉ M.domain := (Finset.mem_sdiff.mp h.property).2
      exact hm h.val ((hf₂ h.val hhdom).trans (congrArg Subtype.val hh))
  · intro hp h hh
    change f h = p at hh
    by_cases hd : h ∈ M.domain
    · exact (Finset.disjoint_left.mp hX hp) (hh ▸ hf₁mem h hd)
    · exact (hnot _ (hf₂mem h hd)).1 (hh.symm ▸ hp)

end PartialMatching

end SudokuResolution

namespace SudokuResolution

/-- A variable of the original formula may become a Boolean constant or
a variable of a smaller formula. Signs of literals are preserved. -/
def evalProjected {A B : Type*} (substitute : A → Bool ⊕ B)
    (value : B → Bool) (x : A) : Bool :=
  (substitute x).elim id value

/-- The nonconstant image of a clause. Constant literals are tracked
separately because a true one makes the whole image tautological. -/
def liveImage {A B : Type*} [DecidableEq B] (substitute : A → Bool ⊕ B)
    (C : Finset (A × Bool)) : Finset (B × Bool) :=
  C.biUnion fun l => (substitute l.1).elim (fun _ => ∅) fun x => {(x,l.2)}

def constantTrue {A B : Type*} (substitute : A → Bool ⊕ B)
    (C : Finset (A × Bool)) : Prop :=
  ∃ l ∈ C, substitute l.1 = .inl l.2

lemma mem_liveImage {A B : Type*} [DecidableEq B]
    (substitute : A → Bool ⊕ B) (C : Finset (A × Bool)) (x : B × Bool) :
    x ∈ liveImage substitute C ↔
      ∃ l ∈ C, substitute l.1 = .inr x.1 ∧ l.2 = x.2 := by
  classical
  rw [liveImage,Finset.mem_biUnion]
  constructor
  · rintro ⟨l,hl,hx⟩
    cases h : substitute l.1 with
    | inl v => simp [h] at hx
    | inr w =>
      have he : x = (w,l.2) := by simpa [h] using hx
      subst x
      exact ⟨l,hl,h,rfl⟩
  · rintro ⟨l,hl,hx,hs⟩
    exact ⟨l,hl,by rw [hx]; simp [hs]⟩

/-- A projected clause is true exactly when a fixed literal makes it true
or some live literal makes it true. -/
lemma evalProjected_clause {A B : Type*} [DecidableEq B]
    (substitute : A → Bool ⊕ B) (value : B → Bool) (C : Finset (A × Bool)) :
    (∃ l ∈ C, evalProjected substitute value l.1 = l.2) ↔
      constantTrue substitute C ∨ ∃ l ∈ liveImage substitute C, value l.1 = l.2 := by
  constructor
  · rintro ⟨l,hl,he⟩
    unfold evalProjected at he
    cases h : substitute l.1 with
    | inl b =>
      left
      have hb : b = l.2 := by simpa [h] using he
      exact ⟨l,hl,h.trans (congrArg Sum.inl hb)⟩
    | inr x =>
      right
      exact ⟨(x,l.2),(mem_liveImage _ _ _).mpr ⟨l,hl,h,rfl⟩,by simpa [h] using he⟩
  · rintro (⟨l,hl,hc⟩ | ⟨x,hx,hv⟩)
    · exact ⟨l,hl,by simp [evalProjected,hc]⟩
    · obtain ⟨l,hl,hp,hs⟩ := (mem_liveImage _ _ _).mp hx
      exact ⟨l,hl,by simp [evalProjected,hp,hs,hv]⟩

end SudokuResolution

namespace SudokuResolution

open PartialMatching

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

def availablePigeons (M : PartialMatching P H) : Finset P :=
  Finset.univ \ M.occupied

def missingSets (M : PartialMatching P H) (surplus : ℕ) : Finset (Finset P) :=
  (availablePigeons M).powersetCard surplus

/-- Missing sets that admit a falsifying critical assignment for a line. -/
noncomputable def falsifyingSets (M : PartialMatching P H) (surplus : ℕ)
    (substitute : V → Bool ⊕ (P × H)) (C : Finset (V × Bool)) : Finset (Finset P) := by
  classical
  exact (missingSets M surplus).filter fun X =>
    ∃ e : H ↪ P, M.agrees e ∧ missing e = X ∧
      ∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2

lemma mem_falsifyingSets (M : PartialMatching P H) (surplus : ℕ)
    (substitute : V → Bool ⊕ (P × H)) (C : Finset (V × Bool)) (X : Finset P) :
    X ∈ falsifyingSets M surplus substitute C ↔
      X ∈ missingSets M surplus ∧ ∃ e : H ↪ P, M.agrees e ∧ missing e = X ∧
        ∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2 := by
  classical
  simp [falsifyingSets]

lemma falsifyingSets_empty (M : PartialMatching P H) (surplus : ℕ)
    (substitute : V → Bool ⊕ (P × H)) (hs : surplus + Fintype.card H = Fintype.card P) :
    falsifyingSets M surplus substitute ∅ = missingSets M surplus := by
  classical
  ext X
  rw [mem_falsifyingSets]
  constructor
  · exact And.left
  · intro hX
    refine ⟨hX,?_⟩
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hX
    have hdis : Disjoint X M.occupied := by
      exact Finset.disjoint_left.mpr fun p hp ho =>
        (Finset.mem_sdiff.mp (hsub hp)).2 ho
    obtain ⟨e,he,hm⟩ := M.realize_missing X hdis (by omega)
    exact ⟨e,he,hm,by simp⟩

lemma falsifyingSets_resolvent (M : PartialMatching P H) (surplus : ℕ)
    (substitute : V → Bool ⊕ (P × H)) (C D : Finset (V × Bool)) (v : V) :
    falsifyingSets M surplus substitute (C.erase (v,true) ∪ D.erase (v,false)) ⊆
      falsifyingSets M surplus substitute C ∪ falsifyingSets M surplus substitute D := by
  classical
  intro X hx
  obtain ⟨hX,e,he,hm,hf⟩ := (mem_falsifyingSets ..).mp hx
  rcases falseParent (evalProjected substitute (matchingBit e)) C D v hf with hC | hD
  · exact Finset.mem_union_left _ ((mem_falsifyingSets ..).mpr ⟨hX,e,he,hm,hC⟩)
  · exact Finset.mem_union_right _ ((mem_falsifyingSets ..).mpr ⟨hX,e,he,hm,hD⟩)

lemma missingSets_positive {M : PartialMatching P H} {surplus : ℕ}
    (h : surplus ≤ (availablePigeons M).card) : 0 < (missingSets M surplus).card := by
  rw [missingSets,Finset.card_powersetCard]
  exact Nat.choose_pos h

lemma falsifying_small_if_pigeon (M : PartialMatching P H) (surplus : ℕ)
    (substitute : V → Bool ⊕ (P × H)) (C : Finset (V × Bool)) (p : P)
    (hs : surplus = 1 ∨ surplus = 2) (hr : 6 < (availablePigeons M).card)
    (forced : ∀ X ∈ falsifyingSets M surplus substitute C, p ∈ X) :
    3 * (falsifyingSets M surplus substitute C).card < (missingSets M surplus).card := by
  classical
  let T := availablePigeons M
  let S := falsifyingSets M surplus substitute C
  have hT : 6 < T.card := hr
  have hsub : S ⊆ (T.powersetCard surplus).filter ({p} ⊆ ·) := by
    intro X hX
    exact Finset.mem_filter.mpr ⟨((mem_falsifyingSets ..).mp hX).1,
      Finset.singleton_subset_iff.mpr (forced X hX)⟩
  have hc := Finset.card_le_card hsub
  change 3 * S.card < (T.powersetCard surplus).card
  rw [Finset.card_powersetCard]
  by_cases hp : p ∈ T
  · rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.singleton_subset_iff.mpr hp)
        (by simp; omega), Finset.card_singleton] at hc
    rcases hs with rfl | rfl
    · simp at hc ⊢
      omega
    · have hsmall : S.card ≤ T.card-1 := by simpa using hc
      rw [Nat.choose_two_right]
      have h := Nat.mul_le_mul_right (T.card-1) (show 7 ≤ T.card by omega)
      have hd : 6 * (T.card-1) + 2 ≤ T.card * (T.card-1) := by omega
      omega
  · have hnone : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro X hX
      have hX' := (Finset.mem_filter.mp (hsub hX)).1
      exact hp ((Finset.mem_powersetCard.mp hX').1 (forced X hX))
    rw [hnone,Finset.card_empty,Nat.mul_zero]
    exact Nat.choose_pos (by rcases hs with rfl | rfl <;> omega)

end
end SudokuResolution

namespace SudokuResolution

/-- Directed boundary edges of a family of fixed-size sets, where one
element is replaced by another. -/
def johnsonBoundary {P : Type*} [DecidableEq P]
    (T A : Finset (Finset P)) (g : ℕ) : Finset (Finset P × Finset P) :=
  (A ×ˢ (T \ A)).filter fun p => (p.1 ∩ p.2).card + 1 = g

theorem boundary_pairs_card {P : Type*} [DecidableEq P]
    (U : Finset P) (A : Finset (Finset P)) (hA : A ⊆ U.powersetCard 2) :
    A.card * ((U.powersetCard 2) \ A).card ≤
      (johnsonBoundary (U.powersetCard 2) A 2).card * (2*U.card+1) := by
  classical
  let T := U.powersetCard 2
  let B := T \ A
  let E := johnsonBoundary T A 2
  let Src := A ×ˢ B
  let C := (↥E) × Option (Bool × ↥U)
  let decode : C → Finset P × Finset P := fun ⟨e,tag⟩ =>
    let (X,Y) := e.val
    match tag with
    | none => (X,Y)
    | some (true,p) => (insert p.val (X \ Y),Y)
    | some (false,p) => (X,insert p.val (Y \ X))
  have edge {X Y : Finset P} (hx : X ∈ A) (hy : Y ∈ B)
      (hi : (X ∩ Y).card = 1) : (X,Y) ∈ E := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,by simp [hi]⟩
  have hex (p : ↥Src) : ∃ q : C, decode q = p.val := by
    rcases p with ⟨⟨X,Y⟩,hp⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    change X ∈ A at hx
    change Y ∈ B at hy
    have hTx := Finset.mem_powersetCard.mp (hA hx)
    have hTy := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hy).1
    have hne : X ≠ Y := fun h =>
      (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
    by_cases hdis : Disjoint X Y
    · obtain ⟨x,u,hu,hXu⟩ := Finset.card_eq_two.mp hTx.2
      obtain ⟨y,v,hv,hYv⟩ := Finset.card_eq_two.mp hTy.2
      have hxx : x ∈ X := by simp [hXu]
      have hyy : y ∈ Y := by simp [hYv]
      have huu : u ∈ X := by simp [hXu]
      have hvv : v ∈ Y := by simp [hYv]
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdis hxx (h.symm ▸ hyy)
      have hxv : x ≠ v := fun h => Finset.disjoint_left.mp hdis hxx (h.symm ▸ hvv)
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdis huu (h.symm ▸ hyy)
      have hUu : u ∈ U := hTx.1 (by simp [hXu])
      have hUv : v ∈ U := hTy.1 (by simp [hYv])
      let Z : Finset P := {x,y}
      have hZT : Z ∈ T := by
        refine Finset.mem_powersetCard.mpr ⟨?_,Finset.card_eq_two.mpr ⟨x,y,hxy,rfl⟩⟩
        intro a ha
        simp [Z] at ha
        rcases ha with rfl | rfl
        · exact hTx.1 (by simp [hXu])
        · exact hTy.1 (by simp [hYv])
      by_cases hz : Z ∈ A
      · have hi : Z ∩ Y = {y} := by
          ext a
          simp only [Z,hYv,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          grind
        have hd : Z \ Y = {x} := by
          ext a
          simp only [Z,hYv,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
          grind
        let e : ↥E := ⟨(Z,Y),edge hz hy (by simp [hi])⟩
        refine ⟨(e,some (true,⟨u,hUu⟩)),?_⟩
        change (insert u (Z \ Y),Y) = (X,Y)
        rw [hd,hXu,Finset.pair_comm u x]
      · have hi : X ∩ Z = {x} := by
          ext a
          simp only [Z,hXu,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          grind
        have hd : Z \ X = {y} := by
          ext a
          simp only [Z,hXu,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
          grind
        let e : ↥E := ⟨(X,Z),edge hx (Finset.mem_sdiff.mpr ⟨hZT,hz⟩) (by simp [hi])⟩
        refine ⟨(e,some (false,⟨v,hUv⟩)),?_⟩
        change (X,insert v (Z \ X)) = (X,Y)
        rw [hd,hYv,Finset.pair_comm v y]
    · have hpos : 0 < (X ∩ Y).card := by
        apply Finset.card_pos.mpr
        exact Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.disjoint_iff_inter_eq_empty] using hdis)
      have hle : (X ∩ Y).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hTx.2.le
      have hn₂ : (X ∩ Y).card ≠ 2 := by
        intro hh
        have h₁ : X ∩ Y = X := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_left (by omega)
        have h₂ : X ⊆ Y := Finset.inter_eq_left.mp h₁
        exact hne (Finset.eq_of_subset_of_card_le h₂ (by omega))
      exact ⟨(⟨(X,Y),edge hx hy (by omega)⟩,none),rfl⟩
  let encode : ↥Src → C := fun p => Classical.choose (hex p)
  have he : Function.Injective encode := by
    intro p q hpq
    apply Subtype.ext
    have hp := Classical.choose_spec (hex p)
    have hq := Classical.choose_spec (hex q)
    exact hp.symm.trans ((congrArg decode hpq).trans hq)
  have hcard := Fintype.card_le_of_injective encode he
  simpa [Src,C,B,T,E,Finset.card_product,Fintype.card_prod,Fintype.card_option,Nat.mul_comm] using hcard

theorem johnson_middle_expands {P : Type*} [DecidableEq P]
    (U : Finset P) (g : ℕ) (hg : g = 1 ∨ g = 2) (hr : 2 ≤ U.card)
    (A : Finset (Finset P)) (hA : A ⊆ U.powersetCard g)
    (hmid₁ : (U.powersetCard g).card ≤ 3*A.card)
    (hmid₂ : 3*A.card ≤ 2*(U.powersetCard g).card) :
    U.card^(g+1) ≤ 576 * (johnsonBoundary (U.powersetCard g) A g).card := by
  classical
  let T := U.powersetCard g
  let B := T \ A
  let E := johnsonBoundary T A g
  have ha : T.card ≤ 3*A.card := hmid₁
  have hb : T.card ≤ 3*B.card := by
    change 3*A.card ≤ 2*T.card at hmid₂
    have hc : B.card = T.card-A.card := Finset.card_sdiff_of_subset hA
    have hle : A.card ≤ T.card := Finset.card_le_card hA
    omega
  change U.card^(g+1) ≤ 576*E.card
  rcases hg with rfl | rfl
  · have hc : T.card = U.card := by simp [T,Finset.card_powersetCard]
    have he : E = A ×ˢ B := by
      apply Finset.filter_eq_self.mpr
      rintro ⟨X,Y⟩ hxy
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      change X ∈ A at hx
      change Y ∈ B at hy
      obtain ⟨x,hx₁⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (hA hx)).2
      obtain ⟨y,hy₁⟩ := Finset.card_eq_one.mp
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hy).1).2
      have hne : x ≠ y := by
        intro h
        exact (Finset.mem_sdiff.mp hy).2 (by simpa [hx₁,hy₁,h] using hx)
      change (X∩Y).card+1=1
      simp [hx₁,hy₁,hne]
    rw [he,Finset.card_product]
    have hp := Nat.mul_le_mul (show U.card ≤ 3*A.card by omega)
      (show U.card ≤ 3*B.card by omega)
    rw [show (1:ℕ)+1=2 by rfl,pow_two]
    have h₁ : (3*A.card)*(3*B.card) = 9*(A.card*B.card) := by ac_rfl
    rw [h₁] at hp
    exact hp.trans (Nat.mul_le_mul_right _ (by decide))
  · have hc : T.card = U.card*(U.card-1)/2 := by
      rw [show T = U.powersetCard 2 from rfl,Finset.card_powersetCard,Nat.choose_two_right]
    have ht : U.card^2 ≤ 4*T.card := by
      have hmul := Nat.mul_le_mul_right U.card (show U.card ≤ 2*(U.card-1) by omega)
      have hdvd : 2 ∣ U.card * (U.card-1) := by
        obtain h|h := Nat.even_or_odd U.card
        · obtain ⟨k,hk⟩ := h
          exact dvd_mul_of_dvd_left ⟨k,by omega⟩ _
        · obtain ⟨k,hk⟩ := h
          exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
      have h₂ : U.card * (U.card-1) = 2*T.card := by
        rw [hc,Nat.mul_div_cancel' hdvd]
      rw [pow_two]
      have h₃ : U.card * (2*(U.card-1)) = 2*(U.card*(U.card-1)) := by ac_rfl
      rw [Nat.mul_comm (2*(U.card-1)) U.card,h₃,h₂] at hmul
      omega
    have hp₁ : U.card^2 ≤ 12*A.card := by omega
    have hp₂ : U.card^2 ≤ 12*B.card := by omega
    have hprod := Nat.mul_le_mul hp₁ hp₂
    have hE : A.card*B.card ≤ E.card*(2*U.card+1) :=
      boundary_pairs_card U A hA
    have hbig : U.card^3 * U.card ≤ (576*E.card)*U.card := calc
      _ = (U.card^2)*(U.card^2) := by rw [← pow_succ,← pow_add]
      _ ≤ (12*A.card)*(12*B.card) := hprod
      _ = 144*(A.card*B.card) := by ac_rfl
      _ ≤ 144*(E.card*(2*U.card+1)) := Nat.mul_le_mul_left _ hE
      _ ≤ 144*(E.card*(4*U.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (576*E.card)*U.card := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hbig (by omega)

theorem boundary_swap {P : Type*} [DecidableEq P] {X Y : Finset P} {g : ℕ}
    (hX : X.card = g) (hY : Y.card = g) (hi : (X∩Y).card+1 = g) :
    ∃ p q, p ∈ X ∧ p ∉ Y ∧ q ∈ Y ∧ q ∉ X ∧
      X\Y = {p} ∧ Y\X = {q} ∧ Y = insert q (X.erase p) := by
  have h₁ : (X\Y).card = 1 := by rw [Finset.card_sdiff,Finset.inter_comm Y X]; omega
  have h₂ : (Y\X).card = 1 := by rw [Finset.card_sdiff]; omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h₂
  have hp₀ : p ∈ X\Y := by simp [hp]
  have hq₀ : q ∈ Y\X := by simp [hq]
  obtain ⟨hpx,hpy⟩ := Finset.mem_sdiff.mp hp₀
  obtain ⟨hqy,hqx⟩ := Finset.mem_sdiff.mp hq₀
  refine ⟨p,q,hpx,hpy,hqy,hqx,hp,hq,?_⟩
  ext x
  simp only [Finset.mem_insert,Finset.mem_erase]
  have hP : x ∈ X ∧ x ∉ Y ↔ x = p := by
    rw [← Finset.mem_sdiff, hp,Finset.mem_singleton]
  have hQ : x ∈ Y ∧ x ∉ X ↔ x = q := by
    rw [← Finset.mem_sdiff,hq,Finset.mem_singleton]
  grind

end SudokuResolution

namespace SudokuResolution

abbrev Atom (P H : Type*) := Bool ⊕ (P × H)

/-- The live terms of a line are precisely an injectively indexed sequence.
Terms outside that sequence are fixed false. -/
def LineEncodes {I J P H : Type*} (line : I → Atom P H) (pattern : J → Atom P H) : Prop :=
  ∃ e : J ↪ I, (∀ j, line (e j) = pattern j) ∧
    ∀ i, (∀ j, e j ≠ i) → line i = .inl false

namespace LineEncodes

variable {I J K P H : Type*} {line : I → Atom P H} {pattern : J → Atom P H}

theorem reindex (h : LineEncodes line pattern) (e : I ≃ K) :
    LineEncodes (line ∘ e.symm) pattern := by
  obtain ⟨f,hf,hrest⟩ := h
  refine ⟨f.trans e.toEmbedding,?_,?_⟩
  · intro j
    simpa using hf j
  · intro k hk
    apply hrest
    intro j he
    exact hk j (by simpa using congrArg e he)

theorem reindexPattern (h : LineEncodes line pattern) (e : K ≃ J) :
    LineEncodes line (pattern ∘ e) := by
  obtain ⟨f,hf,hrest⟩ := h
  refine ⟨e.toEmbedding.trans f,fun k => hf (e k),?_⟩
  intro i hi
  apply hrest
  intro j hj
  obtain ⟨k,rfl⟩ := e.surjective j
  exact hi k hj

theorem onLeft (h : LineEncodes line pattern) :
    LineEncodes (Sum.elim line (fun _ : K => .inl false)) pattern := by
  obtain ⟨f,hf,hrest⟩ := h
  let e : I ↪ I ⊕ K := ⟨Sum.inl,Sum.inl_injective⟩
  refine ⟨f.trans e,fun j => hf j,?_⟩
  intro i hi
  cases i with
  | inl a => exact hrest a (fun j hj => hi j (congrArg Sum.inl hj))
  | inr b => rfl

theorem onRight (h : LineEncodes line pattern) :
    LineEncodes (Sum.elim (fun _ : K => .inl false) line) pattern := by
  obtain ⟨f,hf,hrest⟩ := h
  let e : I ↪ K ⊕ I := ⟨Sum.inr,Sum.inr_injective⟩
  refine ⟨f.trans e,fun j => hf j,?_⟩
  intro i hi
  cases i with
  | inl a => rfl
  | inr b => exact hrest b (fun j hj => hi j (congrArg Sum.inr hj))

theorem same : LineEncodes pattern pattern := by
  exact ⟨Function.Embedding.refl J,fun _ => rfl,fun i hi => (hi i rfl).elim⟩

theorem trueUnique (h : LineEncodes line pattern) (assignment : P × H → Bool)
    (hu : ∀ i j, evalProjected pattern assignment i = true →
      evalProjected pattern assignment j = true → i = j) :
    ∀ i j, evalProjected line assignment i = true →
      evalProjected line assignment j = true → i = j := by
  classical
  obtain ⟨e,he,hn⟩ := h
  have hit {i : I} (hi : evalProjected line assignment i = true) : ∃ k, e k = i := by
    by_contra! hno
    simp [evalProjected,hn i hno] at hi
  intro i j hi hj
  obtain ⟨a,rfl⟩ := hit hi
  obtain ⟨b,rfl⟩ := hit hj
  apply congrArg e
  exact hu a b (by simpa [evalProjected,he] using hi) (by simpa [evalProjected,he] using hj)

theorem someTrue (h : LineEncodes line pattern) (assignment : P × H → Bool)
    (hp : ∃ j, evalProjected pattern assignment j = true) :
    ∃ i, evalProjected line assignment i = true := by
  obtain ⟨e,he,_⟩ := h
  obtain ⟨j,hj⟩ := hp
  exact ⟨e j,by simpa [evalProjected,he] using hj⟩

theorem extend (h : LineEncodes line pattern) (e : I ↪ K) (larger : K → Atom P H)
    (hon : ∀ i, larger (e i) = line i)
    (hoff : ∀ k, (∀ i, e i ≠ k) → larger k = .inl false) :
    LineEncodes larger pattern := by
  classical
  obtain ⟨f,hf,hrest⟩ := h
  refine ⟨f.trans e,fun j => (hon (f j)).trans (hf j),?_⟩
  intro k hk
  by_cases hit : ∃ i, e i = k
  · obtain ⟨i,rfl⟩ := hit
    rw [hon]
    exact hrest i fun j hj => hk j (congrArg e hj)
  · exact hoff k (by simpa only [not_exists] using hit)

end LineEncodes

def fixedLine {I P H : Type*} (line : I → Atom P H) : Prop :=
  LineEncodes line (fun _ : Unit => .inl true)

def pigeonLine {I P H : Type*} (line : I → Atom P H) (p : P) : Prop :=
  LineEncodes line (fun h : H => .inr (p,h))

def holeLine {I P H : Type*} (line : I → Atom P H) (h : H) : Prop :=
  LineEncodes line (fun p : P => .inr (p,h))

def Classified {I P H : Type*} (line : I → Atom P H) : Prop :=
  fixedLine line ∨ (∃ p, pigeonLine line p) ∨ ∃ h, holeLine line h

theorem fixed_iff {I P H : Type*} [DecidableEq I] (i : I)
    (line : I → Atom P H) (h : ∀ j, line j = .inl (decide (j=i))) :
    fixedLine line := by
  refine ⟨⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩,?_ ,?_⟩
  · intro j
    change line i = .inl true
    simp [h]
  · intro j hj
    have hne : j ≠ i := Ne.symm (hj ())
    rw [h,decide_eq_false hne]

namespace Classified

variable {I K P H : Type*} {line : I → Atom P H}

theorem extend (hc : Classified line) (e : I ↪ K) (larger : K → Atom P H)
    (hon : ∀ i, larger (e i) = line i)
    (hoff : ∀ k, (∀ i, e i ≠ k) → larger k = .inl false) :
    Classified larger := by
  rcases hc with h | ⟨p,h⟩ | ⟨j,h⟩
  · exact Or.inl (LineEncodes.extend h e larger hon hoff)
  · exact Or.inr (Or.inl ⟨p,LineEncodes.extend h e larger hon hoff⟩)
  · exact Or.inr (Or.inr ⟨j,LineEncodes.extend h e larger hon hoff⟩)

theorem reindex (hc : Classified line) (e : I ≃ K) :
    Classified (line ∘ e.symm) := by
  rcases hc with h | ⟨p,h⟩ | ⟨j,h⟩
  · exact Or.inl (LineEncodes.reindex h e)
  · exact Or.inr (Or.inl ⟨p,LineEncodes.reindex h e⟩)
  · exact Or.inr (Or.inr ⟨j,LineEncodes.reindex h e⟩)

end Classified
end SudokuResolution

namespace SudokuResolution

namespace Latin

variable {u m : ℕ} [NeZero u] [NeZero m]

abbrev Index (u m : ℕ) := Fin u ⊕ Fin m

/-- Literal projection on the active Latin square of the construction. -/
def project (row col symbol : Index u m) : Atom (Fin u) (Fin m) :=
  match row,col,symbol with
  | .inl r,.inl c,.inl v => .inl (decide (v=r+c))
  | .inr r,.inl c,.inr v => .inr (c,v-r)
  | .inl r,.inr c,.inr v => .inr (r,v-c)
  | .inr r,.inr c,.inl v => .inr (v,r+c)
  | _,_,_ => .inl false

lemma project_comm (r c v : Index u m) : project r c v = project c r v := by
  cases r <;> cases c <;> cases v <;> simp [project,add_comm]

lemma pigeonOfEquiv {I P H : Type*} (p : P) (e : I ≃ H) :
    pigeonLine (fun i => .inr (p,e i)) p := by
  exact ⟨e.symm.toEmbedding,fun j => by simp,fun i h => (h (e i) (by simp)).elim⟩

lemma holeOfEquiv {I P H : Type*} (h : H) (e : I ≃ P) :
    holeLine (fun i => .inr (e i,h)) h := by
  exact ⟨e.symm.toEmbedding,fun j => by simp,fun i h => (h (e i) (by simp)).elim⟩

theorem cellClassified (r c : Index u m) : Classified (project r c) := by
  rcases r with r|r <;> rcases c with c|c
  · left
    have h : fixedLine (P:=Fin u) (H:=Fin m) (fun v => .inl (decide (v=r+c))) :=
      fixed_iff (r+c) _ (fun _ => rfl)
    unfold fixedLine
    convert LineEncodes.onLeft (K:=Fin m) h using 1
    funext x
    cases x <;> rfl
  · right; left
    refine ⟨r,?_⟩
    unfold pigeonLine
    convert LineEncodes.onRight (K:=Fin u) (pigeonOfEquiv r (Equiv.subRight c)) using 1
    funext x
    cases x <;> rfl
  · right; left
    refine ⟨c,?_⟩
    unfold pigeonLine
    convert LineEncodes.onRight (K:=Fin u) (pigeonOfEquiv c (Equiv.subRight r)) using 1
    funext x
    cases x <;> rfl
  · right; right
    refine ⟨r+c,?_⟩
    unfold holeLine
    convert LineEncodes.onLeft (K:=Fin m) (holeOfEquiv (r+c) (Equiv.refl (Fin u))) using 1
    funext x
    cases x <;> rfl

theorem rowClassified (r v : Index u m) : Classified (fun c => project r c v) := by
  rcases r with r|r <;> rcases v with v|v
  · left
    have h : fixedLine (P:=Fin u) (H:=Fin m) (fun c => .inl (decide (v=r+c))) := by
      apply fixed_iff (v-r)
      intro c
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,eq_sub_iff_add_eq]
      rw [add_comm r c,eq_comm]
    unfold fixedLine
    convert LineEncodes.onLeft (K:=Fin m) h using 1
    funext x
    cases x <;> rfl
  · right; left
    refine ⟨r,?_⟩
    unfold pigeonLine
    convert LineEncodes.onRight (K:=Fin u) (pigeonOfEquiv r (Equiv.subLeft v)) using 1
    funext x
    cases x <;> rfl
  · right; left
    refine ⟨v,?_⟩
    unfold pigeonLine
    convert LineEncodes.onRight (K:=Fin u) (pigeonOfEquiv v (Equiv.addLeft r)) using 1
    funext x
    cases x <;> rfl
  · right; right
    refine ⟨v-r,?_⟩
    unfold holeLine
    convert LineEncodes.onLeft (K:=Fin m) (holeOfEquiv (v-r) (Equiv.refl (Fin u))) using 1
    funext x
    cases x <;> rfl

theorem colClassified (c v : Index u m) : Classified (fun r => project r c v) := by
  simpa only [project_comm _ c v] using rowClassified c v

end Latin
end SudokuResolution

namespace SudokuResolution

namespace Grid

variable {n u m : ℕ} [NeZero n] [NeZero u] [NeZero m]

def project (split : Fin n ≃ Latin.Index u m) (r i c j a b : Fin n) : Atom (Fin u) (Fin m) :=
  if i=0 ∧ c=0 then
    if a=0 then Latin.project (split r) (split j) (split b) else .inl false
  else .inl (decide (a=i+c ∧ b=r+j))

theorem swapInner (split : Fin n ≃ Latin.Index u m) (r i c j a b : Fin n) :
    project split r i c j a b = project split r c i j a b := by
  simp [project,show (i=0 ∧ c=0) = (c=0 ∧ i=0) from propext and_comm,add_comm i c]

theorem flip (split : Fin n ≃ Latin.Index u m) (r i c j a b : Fin n) :
    project split r i c j a b = project split j c i r a b := by
  simp [project,show (i=0 ∧ c=0) = (c=0 ∧ i=0) from propext and_comm,add_comm i c,add_comm r j,Latin.project_comm (split r) (split j)]

private def slice (v : Fin n) : Fin n ↪ Fin n × Fin n :=
  ⟨fun j => (v,j),fun _ _ h => congrArg Prod.snd h⟩

theorem cellClassified (split : Fin n ≃ Latin.Index u m) (r i c j : Fin n) :
    Classified (fun v : Fin n × Fin n => project split r i c j v.1 v.2) := by
  by_cases h : i=0 ∧ c=0
  · have hl := (Latin.cellClassified (split r) (split j)).reindex split.symm
    apply hl.extend (slice (0:Fin n))
    · intro b
      change project split r i c j 0 b = _
      simp [project,h]
    · rintro ⟨a,b⟩ ha
      have ha' : a ≠ 0 := by
        intro he
        subst a
        exact ha b rfl
      simp [project,h,ha']
  · left
    apply fixed_iff (i+c,r+j)
    rintro ⟨a,b⟩
    simp [project,h,Prod.mk.injEq]

theorem rowClassified (split : Fin n ≃ Latin.Index u m) (r i a b : Fin n) :
    Classified (fun v : Fin n × Fin n => project split r i v.1 v.2 a b) := by
  by_cases h : i=0 ∧ a=0
  · obtain ⟨hi,ha⟩ := h
    have hl := (Latin.rowClassified (split r) (split b)).reindex split.symm
    apply hl.extend (slice (0:Fin n))
    · intro j
      change project split r i 0 j a b = _
      simp [project,hi,ha]
    · rintro ⟨c,j⟩ hc
      have hc' : c ≠ 0 := by
        intro he
        subst c
        exact hc j rfl
      simp [project,hi,ha,hc',Ne.symm hc']
  · left
    apply fixed_iff (a-i,b-r)
    rintro ⟨c,j⟩
    by_cases h' : i=0 ∧ c=0
    · obtain ⟨hi,hc⟩ := h'
      have ha : a ≠ 0 := fun he => h ⟨hi,he⟩
      simp [project,hi,hc,ha,Ne.symm ha,Prod.mk.injEq]
    · simp only [project,if_neg h',Prod.mk.injEq]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,eq_sub_iff_add_eq,add_comm i c,add_comm r j]
      exact and_congr eq_comm eq_comm

theorem colClassified (split : Fin n ≃ Latin.Index u m) (c j a b : Fin n) :
    Classified (fun v : Fin n × Fin n => project split v.1 v.2 c j a b) := by
  have hr := (rowClassified split j c a b).reindex
    (Equiv.prodComm (Fin n) (Fin n))
  convert hr using 1
  funext v
  exact flip split _ _ _ _ _ _

theorem boxClassified (split : Fin n ≃ Latin.Index u m) (r c a b : Fin n) :
    Classified (fun v : Fin n × Fin n => project split r v.1 c v.2 a b) := by
  convert rowClassified split r c a b using 1
  funext v
  exact swapInner split _ _ _ _ _ _

end Grid
end SudokuResolution

namespace SudokuResolution

namespace Classified

variable {I P H : Type*} [DecidableEq P]
  {line : I → Atom P H}

theorem unique (hc : Classified line) (e : H ↪ P) :
    ∀ i j, evalProjected line (matchingBit e) i = true →
      evalProjected line (matchingBit e) j = true → i = j := by
  rcases hc with h | ⟨p,h⟩ | ⟨k,h⟩
  · exact h.trueUnique (matchingBit e) (fun _ _ _ _ => Subsingleton.elim _ _)
  · apply h.trueUnique (matchingBit e)
    intro i j hi hj
    have h₁ : e i = p := by simpa [evalProjected,matchingBit] using hi
    have h₂ : e j = p := by simpa [evalProjected,matchingBit] using hj
    exact e.injective (h₁.trans h₂.symm)
  · apply h.trueUnique (matchingBit e)
    intro i j hi hj
    have h₁ : e k = i := by simpa [evalProjected,matchingBit] using hi
    have h₂ : e k = j := by simpa [evalProjected,matchingBit] using hj
    exact h₁.symm.trans h₂

theorem coverage [Fintype P] [Fintype H] (hc : Classified line) :
    (∀ e : H ↪ P, ∃ i, evalProjected line (matchingBit e) i = true) ∨
    (∃ p : P, ∀ e : H ↪ P, (∀ i, evalProjected line (matchingBit e) i ≠ true) →
      p ∈ missing e) := by
  rcases hc with h | ⟨p,h⟩ | ⟨k,h⟩
  · left
    intro e
    exact h.someTrue _ ⟨(),rfl⟩
  · right
    refine ⟨p,?_⟩
    intro e hno
    apply (mem_missing e p).mpr
    intro k hk
    obtain ⟨i,hi⟩ := h.someTrue (matchingBit e) ⟨k,by simp [evalProjected,matchingBit,hk]⟩
    exact hno i hi
  · left
    intro e
    exact h.someTrue _ ⟨e k,by simp [evalProjected,matchingBit]⟩

end Classified
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

/-- Every critical assignment satisfies such an axiom, with the possible
exception of the assignments missing one fixed pigeon. -/
def CriticalAxiom (substitute : V → Atom P H) (C : Finset (V × Bool)) : Prop :=
  (∀ e : H ↪ P, ∃ l ∈ C, evalProjected substitute (matchingBit e) l.1 = l.2) ∨
    (∃ p : P, ∀ e : H ↪ P, (∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2) →
      p ∈ missing e)

/-- An exact ordinary resolution trace. -/
def Trace (axioms : Set (Finset (V × Bool))) (L : List (Finset (V × Bool))) : Prop :=
  ∅ ∈ L ∧ ∀ i : Fin L.length, L.get i ∈ axioms ∨
    ∃ j k : Fin L.length, j < i ∧ k < i ∧ ∃ x : V,
       (x,true) ∈ L.get j ∧ (x,false) ∈ L.get k ∧
       L.get i = (L.get j).erase (x,true) ∪ (L.get k).erase (x,false)

theorem axiomSmall (M : PartialMatching P H) (g : ℕ) (hg : g=1 ∨ g=2)
    (hr : 6 < (availablePigeons M).card)
    (subst : V → Atom P H) (C : Finset (V × Bool)) (h : CriticalAxiom subst C) :
    3*(falsifyingSets M g subst C).card < (missingSets M g).card := by
  rcases h with hall | ⟨p,hp⟩
  · have H0 : falsifyingSets M g subst C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨_,e,_,_,hf⟩ := (mem_falsifyingSets ..).mp hX
      obtain ⟨l,hl,ht⟩ := hall e
      exact hf l hl ht
    rw [H0,Finset.card_empty,Nat.mul_zero]
    apply missingSets_positive
    rcases hg with rfl | rfl <;> omega
  · apply falsifying_small_if_pigeon M g subst C p hg hr
    intro X hX
    obtain ⟨_,e,_,hmiss,hf⟩ := (mem_falsifyingSets ..).mp hX
    exact hmiss ▸ hp e hf

theorem traceMiddle (M : PartialMatching P H) (g : ℕ) (hg : g=1 ∨ g=2)
    (hs : g+Fintype.card H=Fintype.card P) (hr : 6 < (availablePigeons M).card)
    (substitute : V → Atom P H) (axioms : Set (Finset (V × Bool)))
    (ha : ∀ C ∈ axioms, CriticalAxiom substitute C)
    (L : List (Finset (V × Bool))) (ht : Trace axioms L) :
    ∃ i : Fin L.length,
      (missingSets M g).card ≤ 3*(falsifyingSets M g substitute (L.get i)).card ∧
      3*(falsifyingSets M g substitute (L.get i)).card ≤ 2*(missingSets M g).card := by
  classical
  apply middleLine L (falsifyingSets M g substitute) (missingSets M g)
  · apply missingSets_positive
    rcases hg with rfl | rfl <;> omega
  · intro i
    rcases ht.2 i with ha' | ⟨j,k,hj,hk,x,_,_,he⟩
    · exact Or.inl (axiomSmall M g hg hr substitute _ (ha _ ha'))
    · exact Or.inr ⟨j,k,hj,hk,by rw [he]; apply falsifyingSets_resolvent⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht.1
    exact ⟨i,by rw [hi,falsifyingSets_empty M g substitute hs]⟩

end
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

def positiveEdges (substitute : V → Atom P H) (C : Finset (V × Bool)) :
    Finset (P × H) :=
  ((liveImage substitute C).filter fun l => l.2 = true).image Prod.fst

def negativeEdges (substitute : V → Atom P H) (C : Finset (V × Bool)) :
    Finset (P × H) :=
  ((liveImage substitute C).filter fun l => l.2 = false).image Prod.fst

@[simp] lemma mem_positiveEdges (substitute : V → Atom P H) (C : Finset (V × Bool))
    (p : P) (h : H) :
    (p,h) ∈ positiveEdges substitute C ↔ ((p,h),true) ∈ liveImage substitute C := by
  simp only [positiveEdges,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨a,b⟩,s⟩,⟨hl,hs⟩,hh⟩
    change s=true at hs
    change (a,b)=(p,h) at hh
    cases hh
    subst s
    exact hl
  · intro hm
    exact ⟨((p,h),true),⟨hm,rfl⟩,rfl⟩

@[simp] lemma mem_negativeEdges (substitute : V → Atom P H) (C : Finset (V × Bool))
    (p : P) (h : H) :
    (p,h) ∈ negativeEdges substitute C ↔ ((p,h),false) ∈ liveImage substitute C := by
  simp only [negativeEdges,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨a,b⟩,s⟩,⟨hl,hs⟩,hh⟩
    change s=false at hs
    change (a,b)=(p,h) at hh
    cases hh
    subst s
    exact hl
  · intro hm
    exact ⟨((p,h),false),⟨hm,rfl⟩,rfl⟩

lemma matching_contains_negative (substitute : V → Atom P H) (C : Finset (V × Bool))
    (e : H ↪ P) (hf : ∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2)
    {p : P} {h : H} (hn : (p,h) ∈ negativeEdges substitute C) : e h = p := by
  have hn' := (mem_negativeEdges substitute C p h).mp hn
  obtain ⟨l,hl,hs,hb⟩ := (mem_liveImage ..).mp hn'
  have he := hf l hl
  simp [evalProjected,hs,hb,matchingBit] at he ⊢
  exact he

lemma swap_agrees (M : PartialMatching P H) (e : H ↪ P) (he : M.agrees e)
    (p : P) (h : H) (hp : ∀ j, e j ≠ p) (hM : h ∉ M.domain) :
    M.agrees (swapMissing e p h) := by
  intro j
  have hne : j.val ≠ h := fun hj => hM (hj ▸ j.property)
  rw [swapMissing_apply e p h hp,if_neg hne]
  exact he j

theorem boundary_witness (M : PartialMatching P H) (g : ℕ)
    (substitute : V → Atom P H) (C : Finset (V × Bool))
    (X Y : Finset P)
    (hE : (X,Y) ∈ johnsonBoundary (missingSets M g) (falsifyingSets M g substitute C) g)
    (e : H ↪ P) (he : M.agrees e) (hX : missing e = X)
    (hf : ∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2) :
    ∃ p h, p ∈ X ∧ h ∉ M.domain ∧ e h ∈ availablePigeons M ∧
      Y = insert (e h) (X.erase p) ∧
      ((p,h) ∈ positiveEdges substitute C ∨ (e h,h) ∈ negativeEdges substitute C) := by
  classical
  unfold johnsonBoundary at hE
  obtain ⟨hm,hshare⟩ := Finset.mem_filter.mp hE
  obtain ⟨hXin,hY⟩ := Finset.mem_product.mp hm
  change X ∈ falsifyingSets M g substitute C at hXin
  change Y ∈ missingSets M g \ falsifyingSets M g substitute C at hY
  obtain ⟨hYall,hYnot⟩ := Finset.mem_sdiff.mp hY
  have hXall := ((mem_falsifyingSets ..).mp hXin).1
  obtain ⟨p,q,hp,_,hq,hqn,_,_,hYeq⟩ := boundary_swap
    (Finset.mem_powersetCard.mp hXall).2 (Finset.mem_powersetCard.mp hYall).2 hshare
  have hqp : q ∈ availablePigeons M := (Finset.mem_powersetCard.mp hYall).1 hq
  have hqmatched : ∃ h, e h = q := by
    by_contra! hno
    exact hqn (hX ▸ (mem_missing e q).mpr hno)
  obtain ⟨h,hh⟩ := hqmatched
  have hp0 : ∀ j, e j ≠ p := (mem_missing e p).mp (hX.symm ▸ hp)
  have hhM : h ∉ M.domain := by
    intro hm
    have ho : q ∈ M.occupied := (M.mem_occupied_iff q).mpr ⟨⟨h,hm⟩,(he ⟨h,hm⟩).symm.trans hh⟩
    exact (Finset.mem_sdiff.mp hqp).2 ho
  have hs : M.agrees (swapMissing e p h) := swap_agrees M e he p h hp0 hhM
  have hmissing : missing (swapMissing e p h) = Y := by
    rw [swapMissing_set e p h (hX.symm ▸ hp),hX,hh,← hYeq]
  have hnew : ∃ l ∈ C, evalProjected substitute (matchingBit (swapMissing e p h)) l.1 = l.2 := by
    by_contra! hn
    exact hYnot ((mem_falsifyingSets ..).mpr ⟨hYall,swapMissing e p h,hs,hmissing,hn⟩)
  have hfixed : ¬ constantTrue substitute C := by
    rintro ⟨l,hl,ht⟩
    exact hf l hl (by simp [evalProjected,ht])
  have hfold : ∀ l ∈ liveImage substitute C, matchingBit e l.1 ≠ l.2 := by
    intro l hl hh
    obtain ⟨ll,hll,ht⟩ := (evalProjected_clause substitute (matchingBit e) C).mpr
      (Or.inr ⟨l,hl,hh⟩)
    exact hf ll hll ht
  have hnew' := ((evalProjected_clause substitute (matchingBit (swapMissing e p h)) C).mp hnew).resolve_left hfixed
  have hs' := clause_swap_witness e p h hp0 (liveImage substitute C) hfold hnew'
  exact ⟨p,h,hp,hhM,hh.symm ▸ hqp,hh.symm ▸ hYeq,
    hs'.imp (mem_positiveEdges substitute C p h).mpr (mem_negativeEdges substitute C (e h) h).mpr⟩

end
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

variable (M : PartialMatching P H) (g : ℕ) (substitute : V → Atom P H)
  (C : Finset (V × Bool))

def availableNegative : Finset (P × H) :=
  (negativeEdges substitute C).filter fun edge => edge.2 ∉ M.domain

theorem boundary_counting :
    (johnsonBoundary (missingSets M g) (falsifyingSets M g substitute C) g).card ≤
    (positiveEdges substitute C).card * ((availablePigeons M).powersetCard (g-1)).card +
      (falsifyingSets M g substitute C).card * g * (availableNegative M substitute C).card := by
  classical
  let U := availablePigeons M
  let A := falsifyingSets M g substitute C
  let T := missingSets M g
  let E := johnsonBoundary T A g
  let Pos := positiveEdges substitute C
  let Neg := availableNegative M substitute C
  let Rem := U.powersetCard (g-1)
  have ex (X : ↥A) : ∃ e : H ↪ P, M.agrees e ∧ missing e = X.val ∧
      ∀ l ∈ C, evalProjected substitute (matchingBit e) l.1 ≠ l.2 :=
    ((mem_falsifyingSets ..).mp X.property).2
  let witness (X : ↥A) : H ↪ P := Classical.choose (ex X)
  have hW (X : ↥A) : M.agrees (witness X) ∧ missing (witness X) = X.val ∧
      ∀ l ∈ C, evalProjected substitute (matchingBit (witness X)) l.1 ≠ l.2 :=
    Classical.choose_spec (ex X)
  let PosTag := ↥Pos × ↥Rem
  let NegTag := Σ X : ↥A, ↥(X.val) × ↥Neg
  let Tag := PosTag ⊕ NegTag
  let read : Tag → Finset P × Finset P := fun t =>
    match t with
    | .inl (v,Z) =>
      let X := insert v.val.1 Z.val
      if hX : X ∈ A then (X,insert (witness ⟨X,hX⟩ v.val.2) Z.val)
      else (X,∅)
    | .inr ⟨X,p,v⟩ => (X.val,insert v.val.1 (X.val.erase p.val))
  have encodes (r : ↥E) : ∃ tag : Tag, read tag = r.val := by
    rcases r with ⟨⟨X,Y⟩,hr⟩
    have hX : X ∈ A :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1
    let x : ↥A := ⟨X,hX⟩
    obtain ⟨he,hm,hf⟩ := hW x
    obtain ⟨p,h,hp,hdom,_,hY,hcase⟩ :=
      boundary_witness M g substitute C X Y hr (witness x) he hm hf
    rcases hcase with hpos | hneg
    · have hXe : X.erase p ∈ Rem := by
        have hXt := Finset.mem_powersetCard.mp (((mem_falsifyingSets ..).mp hX).1)
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset _ _ |>.trans hXt.1,by rw [Finset.card_erase_of_mem hp,hXt.2]⟩
      let v : ↥Pos := ⟨(p,h),hpos⟩
      exact ⟨.inl (v,⟨X.erase p,hXe⟩),by
        change (if hX' : insert p (X.erase p) ∈ A then
          (insert p (X.erase p), insert (witness ⟨_,hX'⟩ h) (X.erase p))
          else (insert p (X.erase p),∅)) = (X,Y)
        rw [Finset.insert_erase hp, dif_pos hX, hY]⟩
    · have hv : (witness x h,h) ∈ Neg := Finset.mem_filter.mpr ⟨hneg,hdom⟩
      exact ⟨.inr ⟨x,⟨p,hp⟩,⟨(witness x h,h),hv⟩⟩,by
        exact Prod.ext rfl hY.symm⟩
  let encode : ↥E → Tag := fun r => Classical.choose (encodes r)
  have hinj : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    have hx := Classical.choose_spec (encodes x)
    have hy := Classical.choose_spec (encodes y)
    exact hx.symm.trans ((congrArg read he).trans hy)
  have hcard := Fintype.card_le_of_injective encode hinj
  have hcNeg : Fintype.card NegTag = A.card*g*Neg.card := by
    change Fintype.card (Σ X : ↥A, ↥(X.val) × ↥Neg) = _
    rw [Fintype.card_sigma]
    have hx (X : ↥A) : X.val.card = g :=
      (Finset.mem_powersetCard.mp (((mem_falsifyingSets ..).mp X.property).1)).2
    simp [Fintype.card_prod,hx,Nat.mul_assoc]
  have hcTag : Fintype.card Tag = Pos.card*Rem.card + A.card*g*Neg.card := by
    change Fintype.card (PosTag ⊕ NegTag) = _
    rw [Fintype.card_sum,hcNeg]
    simp [PosTag,Fintype.card_prod]
  rw [hcTag,Fintype.card_coe] at hcard
  exact hcard

end
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

def LargeLine (substitute : V → Atom P H) (C : Finset (V × Bool)) (m : ℕ) : Prop :=
  m*m ≤ 4608*(positiveEdges substitute C).card ∨
    (m ≤ 4608*(negativeEdges substitute C).card ∧
      ∃ e : H ↪ P, ∀ x ∈ negativeEdges substitute C, e x.2 = x.1)

theorem middle_is_large (M : PartialMatching P H) (g m : ℕ) (hg : g=1 ∨ g=2)
    (hr : 6 < (availablePigeons M).card) (hm : m ≤ 2*(availablePigeons M).card)
    (substitute : V → Atom P H) (C : Finset (V × Bool))
    (hmid₁ : (missingSets M g).card ≤ 3*(falsifyingSets M g substitute C).card)
    (hmid₂ : 3*(falsifyingSets M g substitute C).card ≤ 2*(missingSets M g).card) :
    LargeLine substitute C m := by
  classical
  let U := availablePigeons M
  let r := U.card
  let A := falsifyingSets M g substitute C
  let T := missingSets M g
  let E := johnsonBoundary T A g
  let pos := (positiveEdges substitute C).card
  let neg := (availableNegative M substitute C).card
  have hr' : 6 < r := hr
  have hm' : m ≤ 2*r := hm
  have hg₁ : 1 ≤ g := by omega
  have hg₂ : g ≤ 2 := by omega
  have ha : A ⊆ T := fun X hX => ((mem_falsifyingSets ..).mp hX).1
  have hN : neg ≤ (negativeEdges substitute C).card := Finset.card_filter_le _ _
  by_cases hneg : r ≤ 2304*neg
  · right
    refine ⟨by omega,?_⟩
    have hT : 0 < T.card := missingSets_positive (by omega)
    have hA : 0 < A.card := by
      change T.card ≤ 3*A.card at hmid₁
      omega
    obtain ⟨X,hX⟩ := Finset.card_pos.mp hA
    obtain ⟨_,e,_,_,hf⟩ := (mem_falsifyingSets ..).mp hX
    exact ⟨e,fun ⟨p,h⟩ hx => matching_contains_negative substitute C e hf hx⟩
  · left
    have hEdge : r^(g+1) ≤ 576*E.card :=
      johnson_middle_expands U g hg (by omega) A ha hmid₁ hmid₂
    have hP : ((U.powersetCard (g-1)).card) ≤ r^(g-1) := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_pow _ _
    have hA : A.card ≤ r^g :=
      (Finset.card_le_card ha).trans (by
        change (U.powersetCard g).card ≤ r^g
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_pow _ _)
    have hC : E.card ≤ pos*r^(g-1) + r^g*2*neg :=
      (boundary_counting M g substitute C).trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hg₂)))
    have hbound := hEdge.trans (Nat.mul_le_mul_left 576 hC)
    have hNsmall : 2304*neg < r := lt_of_not_ge hneg
    have hNtwice : 2*(576*(r^g*2*neg)) ≤ r^(g+1) := calc
      _ = r^g*(2304*neg) := by ring
      _ ≤ r^g*r := Nat.mul_le_mul_left _ hNsmall.le
      _ = _ := (pow_succ _ _).symm
    rw [Nat.mul_add] at hbound
    have hp : r^(g+1) ≤ 1152*(pos*r^(g-1)) := by omega
    have hpow : r^(g+1) = r^2*r^(g-1) := by
      rw [←pow_add]
      congr 1
      omega
    rw [hpow,←Nat.mul_assoc] at hp
    have hR : 0 < r := by omega
    have hpos := Nat.le_of_mul_le_mul_right hp (Nat.pow_pos hR)
    have hsq := Nat.mul_le_mul hm' hm'
    have hfact : (2*r)*(2*r) = 4*r^2 := by ring
    rw [hfact] at hsq
    change m*m ≤ 4608*pos
    exact hsq.trans (by omega)

end
end SudokuResolution

namespace SudokuResolution

namespace PartialMatching

variable {P H : Type*} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]

def availableHoles (M : PartialMatching P H) : Finset H :=
  Finset.univ \ M.domain

def choices (M : PartialMatching P H) : Finset (P × H) :=
  availablePigeons M ×ˢ M.availableHoles

lemma availablePigeons_card (M : PartialMatching P H) :
    (availablePigeons M).card = Fintype.card P - M.domain.card := by
  simp [availablePigeons,Finset.card_sdiff]

lemma availableHoles_card (M : PartialMatching P H) :
    M.availableHoles.card = Fintype.card H - M.domain.card := by
  simp [availableHoles,Finset.card_sdiff]

def empty : PartialMatching P H where
  domain := ∅
  placed := ⟨fun h => (Finset.notMem_empty h.val h.property).elim,
    fun x => (Finset.notMem_empty x.val x.property).elim⟩

@[simp] theorem empty_card : (empty (P:=P) (H:=H)).domain.card = 0 := rfl

/-- Proposed placement on the expanded set of occupied holes. -/
private def addValue (M : PartialMatching P H) (p : P) (h : H)
    (z : {z : H // z ∈ insert h M.domain}) : P :=
  if hz : z.val=h then p else
    M.placed ⟨z.val,(Finset.mem_insert.mp z.property).resolve_left hz⟩

/-- Add one choice on an unused pigeon and hole. -/
def add (M : PartialMatching P H) (p : P) (h : H)
    (hp : p ∉ M.occupied) (hh : h ∉ M.domain) : PartialMatching P H := by
  let f := addValue M p h
  have hj : Function.Injective f := by
    intro x y he
    by_cases hx : x.val=h <;> by_cases hy : y.val=h
    · exact Subtype.ext (hx.trans hy.symm)
    · have hq : M.placed ⟨y.val,(Finset.mem_insert.mp y.property).resolve_left hy⟩ = p := by
        simpa [f,addValue,hx,hy] using he.symm
      exact (hp ((M.mem_occupied_iff p).mpr ⟨_,hq⟩)).elim
    · have hq : M.placed ⟨x.val,(Finset.mem_insert.mp x.property).resolve_left hx⟩ = p := by
        simpa [f,addValue,hx,hy] using he
      exact (hp ((M.mem_occupied_iff p).mpr ⟨_,hq⟩)).elim
    · have hq := M.placed.injective (show
        M.placed ⟨x.val,(Finset.mem_insert.mp x.property).resolve_left hx⟩ =
        M.placed ⟨y.val,(Finset.mem_insert.mp y.property).resolve_left hy⟩ from by
          simpa [f,addValue,hx,hy] using he)
      have hxy : x.val=y.val := congrArg (fun z : ↥M.domain => z.val) hq
      exact Subtype.ext hxy
  exact ⟨insert h M.domain,⟨f,hj⟩⟩

theorem add_card (M : PartialMatching P H) (p : P) (h : H)
    (hp : p ∉ M.occupied) (hh : h ∉ M.domain) :
    (M.add p h hp hh).domain.card = M.domain.card+1 := by
  change (insert h M.domain).card = _
  exact Finset.card_insert_of_notMem hh

theorem agrees_old (M : PartialMatching P H) (p : P) (h : H)
    (hp : p ∉ M.occupied) (hh : h ∉ M.domain)
    (e : H ↪ P) (he : (M.add p h hp hh).agrees e) :
    M.agrees e := by
  intro j
  have hne : j.val ≠ h := fun h' => hh (h' ▸ j.property)
  have he' := he ⟨j.val,Finset.mem_insert_of_mem j.property⟩
  refine he'.trans ?_
  change addValue M p h ⟨j.val,Finset.mem_insert_of_mem j.property⟩ = M.placed j
  unfold addValue
  rw [dif_neg hne]

theorem agrees_added (M : PartialMatching P H) (p : P) (h : H)
    (hp : p ∉ M.occupied) (hh : h ∉ M.domain)
    (e : H ↪ P) (he : (M.add p h hp hh).agrees e) :
    e h = p := by
  refine (he ⟨h,Finset.mem_insert_self _ _⟩).trans ?_
  change addValue M p h ⟨h,Finset.mem_insert_self _ _⟩ = p
  unfold addValue
  rw [dif_pos rfl]

theorem choice_available (M : PartialMatching P H) {p : P} {h : H}
    (hv : (p,h) ∈ M.choices) : p ∉ M.occupied ∧ h ∉ M.domain := by
  obtain ⟨hp,hh⟩ := Finset.mem_product.mp hv
  exact ⟨(Finset.mem_sdiff.mp hp).2,(Finset.mem_sdiff.mp hh).2⟩

end PartialMatching
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

open PartialMatching

/-- A new edge can satisfy a clause by asserting a positive variable or
by making a competing negative variable false. -/
def triggers (substitute : V → Atom P H) (C : Finset (V × Bool)) (x : P × H) : Prop :=
  x ∈ positiveEdges substitute C ∨
    ∃ h₀, h₀ ≠ x.2 ∧ (x.1,h₀) ∈ negativeEdges substitute C

noncomputable instance (substitute : V → Atom P H) (C : Finset (V × Bool)) (x : P × H) :
    Decidable (triggers substitute C x) := Classical.propDecidable _

def forced (M : PartialMatching P H) (substitute : V → Atom P H) (C : Finset (V × Bool)) : Prop :=
  ∀ e : H ↪ P, M.agrees e → ∃ l ∈ C, evalProjected substitute (matchingBit e) l.1 = l.2

theorem forced_of_trigger (M : PartialMatching P H) (substitute : V → Atom P H)
    (C : Finset (V × Bool)) (p : P) (h : H) (hp : p ∉ M.occupied) (hh : h ∉ M.domain)
    (hit : triggers substitute C (p,h)) :
    forced (M.add p h hp hh) substitute C := by
  intro e he
  have hadd := M.agrees_added p h hp hh e he
  apply (evalProjected_clause substitute (matchingBit e) C).mpr
  right
  rcases hit with hpos | ⟨h₀,hne,hneg⟩
  · exact ⟨((p,h),true),(mem_positiveEdges _ _ _ _).mp hpos,by simp [matchingBit,hadd]⟩
  · have hnot : e h₀ ≠ p := fun hp' => hne (e.injective (hp'.trans hadd.symm))
    exact ⟨((p,h₀),false),(mem_negativeEdges _ _ _ _).mp hneg,by simp [matchingBit,hnot]⟩

theorem lost_choices (M : PartialMatching P H) (S : Finset (P × H)) :
    S.card ≤ (S ∩ M.choices).card +
      (Fintype.card P + Fintype.card H)*M.domain.card := by
  classical
  have hsub : S \ M.choices ⊆
      (M.occupied ×ˢ (Finset.univ : Finset H)) ∪
        ((Finset.univ : Finset P) ×ˢ M.domain) := by
    rintro ⟨p,h⟩ hv
    have hno := (Finset.mem_sdiff.mp hv).2
    have himp : p ∉ M.occupied → h ∈ M.domain := by
      simpa [choices,availablePigeons,availableHoles] using hno
    have hu : p ∈ M.occupied ∨ h ∈ M.domain := by
      by_cases hp : p ∈ M.occupied
      · exact Or.inl hp
      · exact Or.inr (himp hp)
    simpa using hu
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product,Finset.card_univ,occupied_card] at hcard
  have hsum : (S \ M.choices).card+(S ∩ M.choices).card=S.card :=
    Finset.card_sdiff_add_card_inter _ _
  rw [Nat.add_mul,Nat.mul_comm (Fintype.card H)] 
  omega

theorem density_of_large (M : PartialMatching P H) (m g : ℕ)
    (hm : Fintype.card H = m) (hp : Fintype.card P = m+g) (hg : g ≤ 2)
    (hbig : 10 ≤ m) (hused : M.domain.card ≤ m/100000)
    (substitute : V → Atom P H) (C : Finset (V × Bool))
    (hlarge : LargeLine substitute C m) :
    M.choices.card ≤ 40000 * (M.choices.filter (triggers substitute C)).card := by
  classical
  let k := M.domain.card
  let hits := M.choices.filter (triggers substitute C)
  have hk : k ≤ m/100000 := hused
  have hk' : 100000*k ≤ m := by omega
  have hc : M.choices.card ≤ 2*(m*m) := by
    rw [choices,Finset.card_product,availablePigeons_card,availableHoles_card,hm,hp]
    have hi : m+g-M.domain.card ≤ 2*m := by omega
    calc
      _ ≤ (2*m)*m := Nat.mul_le_mul hi (by omega)
      _ = 2*(m*m) := by ring
  change M.choices.card ≤ 40000*hits.card
  rcases hlarge with hpos | ⟨hneg,e,he⟩
  · let Pos := positiveEdges substitute C
    have hchoice : Pos ∩ M.choices ⊆ hits := by
      intro x hx
      obtain ⟨hs,hc⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_filter.mpr ⟨hc,Or.inl hs⟩
    have hlose := lost_choices M Pos
    rw [hm,hp] at hlose
    change Pos.card ≤ (Pos∩M.choices).card+(m+g+m)*k at hlose
    have hL : (m+g+m)*k ≤ (3*m)*k :=
      Nat.mul_le_mul_right _ (by omega)
    have hhk := Nat.mul_le_mul_left m hk'
    have hkk : 100000*(m*k) ≤ m*m := by
      simpa only [Nat.mul_left_comm] using hhk
    rw [Nat.mul_assoc] at hL
    have hhits := Finset.card_le_card hchoice
    have hpos' : m*m ≤ 4608*Pos.card := hpos
    omega
  · let Neg := negativeEdges substitute C
    let Alive := Neg.filter fun x => x.1 ∉ M.occupied
    have hdiscard : (Neg \ Alive).card ≤ M.occupied.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        have h := Finset.mem_sdiff.mp hx
        change x.1 ∈ M.occupied
        by_contra ht
        exact h.2 (Finset.mem_filter.mpr ⟨h.1,ht⟩)
      · intro x hx y hy heq
        have hx' := he x (Finset.mem_sdiff.mp hx).1
        have hy' := he y (Finset.mem_sdiff.mp hy).1
        exact Prod.ext heq (e.injective (hx'.trans (heq.trans hy'.symm)))
    have hAlsub : Alive ⊆ Neg := Finset.filter_subset _ _
    have hsum := Finset.card_sdiff_add_card_eq_card hAlsub
    have hdiscard' : (Neg \ Alive).card ≤ k := by simpa [k] using hdiscard
    have hneg' : m ≤ 4608*Neg.card := hneg
    have hA : m ≤ 9216*Alive.card := by omega
    let hitsFor (x : P × H) := (M.availableHoles.erase x.2).image (fun h => (x.1,h))
    have hpair : (Alive : Set (P × H)).PairwiseDisjoint hitsFor := by
      intro x hx y hy hne
      apply Finset.disjoint_left.mpr
      intro w hwx hwy
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hwx
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hwy
      have hh : x.1=y.1 := (Prod.ext_iff.mp (hu.trans hv.symm)).1
      have hx' := he x (Finset.mem_filter.mp hx).1
      have hy' := he y (Finset.mem_filter.mp hy).1
      exact hne (Prod.ext hh (e.injective (hx'.trans (hh.trans hy'.symm))))
    have hcover : Alive.biUnion hitsFor ⊆ hits := by
      intro z hz
      obtain ⟨x,hx,hz'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hz'
      have hAlive := Finset.mem_filter.mp hx
      obtain ⟨hne,havail⟩ := Finset.mem_erase.mp hh
      refine Finset.mem_filter.mpr ⟨?_,Or.inr ⟨x.2,Ne.symm hne,?_⟩⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hAlive.2⟩,havail⟩
      · simpa only [Prod.mk.eta] using hAlive.1
    have hD (x : P × H) : m ≤ 2*(hitsFor x).card := by
      have heq : (hitsFor x).card = (M.availableHoles.erase x.2).card :=
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      have hlen : M.availableHoles.card = m-k := by
        rw [availableHoles_card,hm]
      rw [heq,Finset.card_erase_eq_ite]
      split <;> omega
    have hcover' := Finset.card_le_card hcover
    rw [Finset.card_biUnion hpair] at hcover'
    have hproduction : m*Alive.card ≤ 2*hits.card := calc
      _ = ∑ _x ∈ Alive,m := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ Alive,2*(hitsFor x).card := Finset.sum_le_sum (fun x _ => hD x)
      _ = 2*∑ x ∈ Alive,(hitsFor x).card := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hcover'
    have hmin := Nat.mul_le_mul_left m hA
    have haux : m*(9216*Alive.card) = 9216*(m*Alive.card) := by ring
    rw [haux] at hmin
    have hh := Nat.mul_le_mul_left 9216 hproduction
    rw [←Nat.mul_assoc] at hh
    omega

end
end SudokuResolution

namespace SudokuResolution

section
variable {P H V : Type*} [Fintype P] [Fintype H] [DecidableEq P]
  [DecidableEq H] [DecidableEq V]

open PartialMatching

noncomputable def remainingLarge (M : PartialMatching P H) (m : ℕ)
    (substitute : V → Atom P H) (L : List (Finset (V × Bool))) : Finset (Fin L.length) := by
  classical
  exact Finset.univ.filter fun i => LargeLine substitute (L.get i) m ∧
    ¬forced M substitute (L.get i)

theorem bound_refutation (m g : ℕ) (hm : Fintype.card H=m) (hp : Fintype.card P=m+g)
    (hg : g=1 ∨ g=2) (hbig : 10 ≤ m)
    (substitute : V → Atom P H) (axioms : Set (Finset (V × Bool)))
    (ha : ∀ C ∈ axioms, CriticalAxiom substitute C)
    (L : List (Finset (V × Bool))) (ht : Trace axioms L) :
    40000^(m/100000) ≤ 39999^(m/100000) * L.length := by
  classical
  let steps := m/100000
  let rem (M : PartialMatching P H) := remainingLarge M m substitute L
  let mass (M : PartialMatching P H) := (rem M).card
  let valid (i : ℕ) (M : PartialMatching P H) := M.domain.card=i
  let initial : PartialMatching P H := PartialMatching.empty
  have h_g : g ≤ 2 := by omega
  have hstep : ∀ i < steps, ∀ M, valid i M →
      ∃ M', valid (i+1) M' ∧ 40000*mass M' ≤ (40000-1)*mass M := by
    intro i hi M hM
    change M.domain.card=i at hM
    have hu : M.domain.card ≤ m/100000 := by omega
    let cover (k : Fin L.length) (edge : P × H) := triggers substitute (L.get k) edge
    have hchoice : M.choices.Nonempty := by
      apply Finset.card_pos.mp
      rw [choices,Finset.card_product,availablePigeons_card,availableHoles_card,hm,hp]
      exact Nat.mul_pos (by omega) (by omega)
    have hdensity : ∀ k ∈ rem M, M.choices.card ≤
        40000*(M.choices.filter (cover k)).card := by
      intro k hk
      have hk' : LargeLine substitute (L.get k) m :=
        (Finset.mem_filter.mp (show k ∈ remainingLarge M m substitute L from hk)).2.1
      exact density_of_large M m g hm hp h_g hbig hu substitute _ hk'
    obtain ⟨⟨p,h⟩,hpick,hkeep⟩ := averageStep (rem M) M.choices hchoice cover 40000 hdensity
    obtain ⟨hp',hh'⟩ := M.choice_available hpick
    let M' := M.add p h hp' hh'
    have hvalid : valid (i+1) M' := by
      change M'.domain.card=i+1
      rw [M.add_card p h hp' hh',hM]
    have hremain : rem M' ⊆ (rem M).filter (fun k => ¬cover k (p,h)) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp (show k ∈ remainingLarge M' m substitute L from hk)).2
      have hkeep₁ : k ∈ rem M := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,hk'.1,?_⟩
        intro hf
        exact hk'.2 (fun e he => hf e (M.agrees_old p h hp' hh' e he))
      have hkeep₂ : ¬cover k (p,h) := fun he =>
        hk'.2 (forced_of_trigger M substitute _ p h hp' hh' he)
      exact Finset.mem_filter.mpr ⟨hkeep₁,hkeep₂⟩
    have hcard := Finset.card_le_card hremain
    have hpart := Finset.card_filter_add_card_filter_not
      (s:=rem M) (p:=fun k => cover k (p,h))
    refine ⟨M',hvalid,?_⟩
    change 40000*(rem M').card ≤ 39999*(rem M).card
    omega
  have hremain : ∀ M, valid steps M → 0 < mass M := by
    intro M hM
    change M.domain.card = m/100000 at hM
    have hcard : (availablePigeons M).card = m+g-M.domain.card := by
      rw [availablePigeons_card,hp]
    have hr : 6 < (availablePigeons M).card := by omega
    have hsurplus : g + Fintype.card H = Fintype.card P := by omega
    obtain ⟨i,h₁,h₂⟩ := traceMiddle M g hg hsurplus hr substitute axioms ha L ht
    have hlarge := middle_is_large M g m hg hr (by omega) substitute (L.get i) h₁ h₂
    have hnonempty : 0 < (falsifyingSets M g substitute (L.get i)).card := by
      have hT : 0 < (missingSets M g).card := missingSets_positive (by omega)
      omega
    obtain ⟨X,hX⟩ := Finset.card_pos.mp hnonempty
    obtain ⟨_,e,he,_,hf⟩ := (mem_falsifyingSets ..).mp hX
    apply Finset.card_pos.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlarge,?_⟩⟩
    intro hforced
    obtain ⟨l,hl,htrue⟩ := hforced e he
    exact hf l hl htrue
  have hexp := eliminationBound mass valid 40000 initial steps rfl hstep hremain
  have hsmall : mass initial ≤ L.length :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact hexp.trans (Nat.mul_le_mul_left _ hsmall)

end
end SudokuResolution

namespace OpenProblems.QEDE223

/-- Size of the prescribed Latin subsquare. -/
def largeSide (n : ℕ) : ℕ := n - (n-1)/2

/-- Explicit givens before encoding as a Boolean string. -/
def hardGivens (n : ℕ) : Set (Cell n × Fin (n^2)) :=
  fun ((row,col),symbol) =>
    if (row : ℕ) % n = 0 ∧ (col : ℕ) / n = 0 then
      (row : ℕ) / n < largeSide n ∧ (col : ℕ) < largeSide n ∧
        (symbol : ℕ) = ((row : ℕ) / n + (col : ℕ)) % largeSide n
    else
      (symbol : ℕ) = (((row : ℕ) % n + (col : ℕ) / n) % n) * n +
        (((row : ℕ) / n + (col : ℕ) % n) % n)

theorem hardGivens_partial (n : ℕ) : IsPartialAssignment (hardGivens n) := by
  rintro ⟨r,c⟩ v w hv hw
  let active := (r : ℕ) % n = 0 ∧ (c : ℕ) / n = 0
  let fixed := (((r : ℕ) % n + (c : ℕ) / n) % n)*n +
    (((r : ℕ) / n + (c : ℕ) % n) % n)
  let cyclic := ((r : ℕ) / n + (c : ℕ)) % largeSide n
  change (if active then (r : ℕ) / n < largeSide n ∧ (c : ℕ) < largeSide n ∧
    v.val = cyclic else v.val = fixed) at hv
  change (if active then (r : ℕ) / n < largeSide n ∧ (c : ℕ) < largeSide n ∧
    w.val = cyclic else w.val = fixed) at hw
  by_cases hh : active
  · rw [if_pos hh] at hv hw
    exact Fin.ext (hv.2.2.trans hw.2.2.symm)
  · rw [if_neg hh] at hv hw
    exact Fin.ext (hv.trans hw.symm)

lemma bound_digit_pair {n a b : ℕ} (ha : a < n) (hb : b < n) : a*n+b < n^2 := by
  have h := Nat.mul_le_mul_right n (show a+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at h
  rw [pow_two]
  omega

lemma digit_rem {n a b : ℕ} (hb : b < n) : (a*n+b)%n = b := by
  rw [Nat.mul_comm a n,Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

lemma digit_quot {n a b : ℕ} (hb : b < n) : (a*n+b)/n = a := by
  rw [Nat.mul_comm a n,Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]

lemma shifted_rem {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + ((b+n-a)%n))%n = b := by
  rw [Nat.add_mod_mod, show a+(b+n-a)=b+n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hb]

lemma mandatory_given {n : ℕ} {a : SVar n → Bool}
    (model : ∀ C ∈ sud n (hardGivens n), ∃ l ∈ C, a l.1 = l.2)
    (g : SVar n) (hg : g ∈ hardGivens n) : a g = true := by
  have hon : ({(g,true)} : Clause n) ∈ sud n (hardGivens n) := by
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨g,hg,rfl⟩)))
  obtain ⟨l,hl,he⟩ := model _ hon
  simpa only [Finset.mem_singleton.mp hl] using he

lemma model_cell_filled {n : ℕ} {a : SVar n → Bool}
    (model : ∀ C ∈ sud n (hardGivens n), ∃ l ∈ C, a l.1 = l.2)
    (c : Cell n) : ∃ v, a (c,v) = true := by
  have hon : (Finset.univ.image fun v => ((c,v),true)) ∈ sud n (hardGivens n) :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨c,rfl⟩)))
  obtain ⟨l,hl,he⟩ := model _ hon
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨v,he⟩

lemma model_unit_unique {n : ℕ} {a : SVar n → Bool}
    (model : ∀ C ∈ sud n (hardGivens n), ∃ l ∈ C, a l.1 = l.2)
    {U : Finset (Cell n)} (hU : U ∈ units n) {c c' : Cell n}
    (hc : c ∈ U) (hc' : c' ∈ U) (v : Fin (n^2)) (ha : a (c,v) = true)
    (ha' : a (c',v) = true) : c = c' := by
  by_contra hne
  have hon : ({((c,v),false),((c',v),false)} : Clause n) ∈ sud n (hardGivens n) :=
    Or.inl (Or.inr ⟨U,hU,c,hc,c',hc',hne,v,rfl⟩)
  obtain ⟨l,hl,he⟩ := model _ hon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> simp_all

lemma model_row_unique {n : ℕ} {a : SVar n → Bool}
    (model : ∀ C ∈ sud n (hardGivens n), ∃ l ∈ C, a l.1 = l.2)
    {c c' : Cell n} (hr : c.1 = c'.1) {v : Fin (n^2)} (ha : a (c,v) = true)
    (ha' : a (c',v) = true) : c = c' := by
  let U := Finset.univ.filter (fun t : Cell n => t.1 = c.1)
  exact model_unit_unique model (U:=U) (Or.inl (Or.inl ⟨c.1,rfl⟩))
    (by simp [U]) (by simp [U,hr]) v ha ha'

lemma model_col_unique {n : ℕ} {a : SVar n → Bool}
    (model : ∀ C ∈ sud n (hardGivens n), ∃ l ∈ C, a l.1 = l.2)
    {c c' : Cell n} (hr : c.2 = c'.2) {v : Fin (n^2)} (ha : a (c,v) = true)
    (ha' : a (c',v) = true) : c = c' := by
  let U := Finset.univ.filter (fun t : Cell n => t.2 = c.2)
  exact model_unit_unique model (U:=U) (Or.inl (Or.inr ⟨c.2,rfl⟩))
    (by simp [U]) (by simp [U,hr]) v ha ha'

theorem hardGivens_unsatisfiable {n : ℕ} (hn : 3 ≤ n) :
    ¬ Satisfiable (sud n (hardGivens n)) := by
  rintro ⟨a,model⟩
  let u := largeSide n
  have hnpos : 0 < n := by omega
  have hu₀ : 0 < u := by dsimp [u,largeSide]; omega
  have hu : u < n := by dsimp [u,largeSide]; omega
  have hcount : n-u < u := by dsimp [u,largeSide]; omega
  let r : Fin (n^2) := ⟨u*n, by simpa using bound_digit_pair hu hnpos⟩
  let cell (j : Fin u) : Cell n := (r,⟨j.val, by
    simpa using bound_digit_pair (a:=0) hnpos (j.isLt.trans hu)⟩)
  choose symbol hsymbol using fun j => model_cell_filled model (cell j)
  have hsymbol_lt (j : Fin u) : (symbol j).val < n := by
    by_contra! h
    let v := (symbol j).val
    let b := v%n
    let k := v/n
    have hb : b < n := Nat.mod_lt _ hnpos
    have hk : k < n := (Nat.div_lt_iff_lt_mul hnpos).mpr (by simpa [pow_two] using (symbol j).isLt)
    have hkpos : 0 < k := Nat.div_pos_iff.mpr ⟨hnpos,h⟩
    let c' : Fin (n^2) := ⟨k*n+(b+n-u)%n, bound_digit_pair hk (Nat.mod_lt _ hnpos)⟩
    have hcd : (c' : ℕ)/n=k := digit_quot (Nat.mod_lt _ hnpos)
    have hcm : (c' : ℕ)%n=(b+n-u)%n := digit_rem (Nat.mod_lt _ hnpos)
    have hrq : (r : ℕ)/n=u := by simpa [r] using digit_quot (a:=u) hnpos
    have hrr : (r : ℕ)%n=0 := by simp [r]
    have hg : ((r,c'),symbol j) ∈ hardGivens n := by
      change (if (r:ℕ)%n=0 ∧ (c':ℕ)/n=0 then _ else _) 
      rw [hcd,hrr,if_neg (by simp [hkpos.ne']),hrq,hcm,Nat.zero_add,
        Nat.mod_eq_of_lt hk,shifted_rem hu hb]
      simpa [Nat.mul_comm] using (Nat.div_add_mod v n).symm
    have he := model_row_unique model (c:=cell j) (c':=(r,c')) rfl
      (hsymbol j) (mandatory_given model _ hg)
    have hzero : (j : ℕ)/n=0 := Nat.div_eq_of_lt (j.isLt.trans hu)
    have heq : (j:ℕ) = (c':ℕ) := congrArg (fun c : Cell n => c.2.val) he
    rw [heq,hcd] at hzero
    omega
  have hsymbol_ge (j : Fin u) : u ≤ (symbol j).val := by
    by_contra! h
    let v := (symbol j).val
    let k := (v+u-j.val)%u
    have hk : k < u := Nat.mod_lt _ hu₀
    let r' : Fin (n^2) := ⟨k*n, by simpa using bound_digit_pair (hk.trans hu) hnpos⟩
    have hrq : (r' : ℕ)/n=k := by simpa [r'] using digit_quot (a:=k) hnpos
    have hrr : (r' : ℕ)%n=0 := by simp [r']
    have hcol : (cell j).2.val / n=0 := Nat.div_eq_of_lt (j.isLt.trans hu)
    have hmod : (k + (j:ℕ))%u = v := by
      rw [Nat.add_comm k,shifted_rem j.isLt h]
    have hg : ((r',(cell j).2),symbol j) ∈ hardGivens n := by
      change (if (r':ℕ)%n=0 ∧ (cell j).2.val/n=0 then _ else _)
      rw [hrr,hcol,if_pos (by simp),hrq]
      exact ⟨hk,j.isLt,hmod.symm⟩
    have he := model_col_unique model (c:=cell j) (c':=(r',(cell j).2)) rfl
      (hsymbol j) (mandatory_given model _ hg)
    have hrow : (r : ℕ) = (r' : ℕ) := congrArg (fun c : Cell n => c.1.val) he
    have hrq₀ : (r : ℕ)/n=u := by simpa [r] using digit_quot (a:=u) hnpos
    rw [hrow,hrq] at hrq₀
    omega
  let f (j : Fin u) : Fin (n-u) :=
    ⟨(symbol j).val-u, by have := hsymbol_lt j; omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have hs : symbol i = symbol j := by
      apply Fin.ext
      have hh := congrArg Fin.val he
      change (symbol i).val-u = (symbol j).val-u at hh
      have h₁ := hsymbol_ge i
      have h₂ := hsymbol_ge j
      omega
    have h' := model_row_unique model (c:=cell i) (c':=cell j) rfl
      (hsymbol i) (hs ▸ hsymbol j)
    exact Fin.ext (congrArg (fun c : Cell n => c.2.val) h')
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  exact hcount.not_ge hcard

end OpenProblems.QEDE223

namespace OpenProblems.QEDE223

open SudokuResolution

/-- Encode a pair of base-n digits using the board's row-major order. -/
def packDigits (n : ℕ) : Fin n × Fin n ≃ Fin (n^2) :=
  finProdFinEquiv.trans (finCongr (pow_two n).symm)

@[simp] lemma packDigits_val {n : ℕ} (a b : Fin n) :
    (packDigits n (a,b)).val = a.val*n+b.val := by
  change b.val+n*a.val=a.val*n+b.val
  ac_rfl

@[simp] lemma packDigits_div {n : ℕ} (a b : Fin n) :
    (packDigits n (a,b)).val / n = a.val := by
  rw [packDigits_val,digit_quot b.isLt]

@[simp] lemma packDigits_mod {n : ℕ} (a b : Fin n) :
    (packDigits n (a,b)).val % n = b.val := by
  rw [packDigits_val,digit_rem b.isLt]

@[simp] lemma unpackDigits_fst {n : ℕ} (a : Fin (n^2)) :
    ((packDigits n).symm a).1.val = a.val/n := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (packDigits n).surjective a
  rw [Equiv.symm_apply_apply,packDigits_div]

@[simp] lemma unpackDigits_snd {n : ℕ} (a : Fin (n^2)) :
    ((packDigits n).symm a).2.val = a.val%n := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (packDigits n).surjective a
  rw [Equiv.symm_apply_apply,packDigits_mod]

def boardProject {n u m : ℕ} [NeZero n] [NeZero u] [NeZero m]
    (split : Fin n ≃ Latin.Index u m) (g : SVar n) : Atom (Fin u) (Fin m) :=
  let r := (packDigits n).symm g.1.1
  let c := (packDigits n).symm g.1.2
  let v := (packDigits n).symm g.2
  Grid.project split r.1 r.2 c.1 c.2 v.1 v.2

@[simp] lemma boardProject_pack {n u m : ℕ} [NeZero n] [NeZero u] [NeZero m]
    (split : Fin n ≃ Latin.Index u m) (r i c j a b : Fin n) :
    boardProject split ((packDigits n (r,i),packDigits n (c,j)),packDigits n (a,b)) =
      Grid.project split r i c j a b := by
  simp [boardProject]

theorem boardCellLine {n u m : ℕ} [NeZero n] [NeZero u] [NeZero m]
    (split : Fin n ≃ Latin.Index u m) (c : Cell n) :
    Classified (fun v => boardProject split (c,v)) := by
  obtain ⟨⟨r,i⟩,hr⟩ := (packDigits n).surjective c.1
  obtain ⟨⟨k,j⟩,hk⟩ := (packDigits n).surjective c.2
  have hc : c=(packDigits n (r,i),packDigits n (k,j)) := Prod.ext hr.symm hk.symm
  subst c
  have hl := (Grid.cellClassified split r i k j).reindex (packDigits n)
  convert hl using 1
  funext v
  obtain ⟨⟨a,b⟩,rfl⟩ := (packDigits n).surjective v
  simp [Function.comp_def]

/-- Transport the coordinate classification to the board's row, column and
box finsets. -/
theorem boardUnitLine {n u m : ℕ} [NeZero n] [NeZero u] [NeZero m]
    (split : Fin n ≃ Latin.Index u m) (U : Finset (Cell n)) (hU : U ∈ units n)
    (v : Fin (n^2)) :
    Classified (fun c : ↥U => boardProject split (c.val,v)) := by
  classical
  obtain ⟨⟨a,b⟩,rfl⟩ := (packDigits n).surjective v
  unfold units at hU
  rcases hU with (⟨row,rfl⟩ | ⟨col,rfl⟩) | ⟨band,stack,rfl⟩
  · obtain ⟨⟨r,i⟩,rfl⟩ := (packDigits n).surjective row
    let row : Fin (n^2) := packDigits n (r,i)
    let target := Finset.univ.filter (fun c : Cell n => c.1=row)
    let f (k : Fin n × Fin n) : ↥target := ⟨(row,packDigits n k),by simp [target]⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro x y he
        exact (packDigits n).injective (congrArg (fun c : ↥target => c.val.2) he)
      · intro c
        have hc : c.val.1 = row := (Finset.mem_filter.mp c.property).2
        refine ⟨(packDigits n).symm c.val.2,?_⟩
        apply Subtype.ext
        exact Prod.ext hc.symm ((packDigits n).apply_symm_apply _)
    let e := Equiv.ofBijective f hbij
    have hl := (Grid.rowClassified split r i a b).reindex e
    convert hl using 1
    funext c
    obtain ⟨⟨k,j⟩,rfl⟩ := e.surjective c
    simp [e,f,row,Function.comp_def]
  · obtain ⟨⟨k,j⟩,rfl⟩ := (packDigits n).surjective col
    let col : Fin (n^2) := packDigits n (k,j)
    let target := Finset.univ.filter (fun c : Cell n => c.2=col)
    let f (r : Fin n × Fin n) : ↥target := ⟨(packDigits n r,col),by simp [target]⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro x y he
        exact (packDigits n).injective (congrArg (fun c : ↥target => c.val.1) he)
      · intro c
        have hc : c.val.2 = col := (Finset.mem_filter.mp c.property).2
        refine ⟨(packDigits n).symm c.val.1,?_⟩
        apply Subtype.ext
        exact Prod.ext ((packDigits n).apply_symm_apply _) hc.symm
    let e := Equiv.ofBijective f hbij
    have hl := (Grid.colClassified split k j a b).reindex e
    convert hl using 1
    funext c
    obtain ⟨⟨r,i⟩,rfl⟩ := e.surjective c
    simp [e,f,col,Function.comp_def]
  · let target := Finset.univ.filter (fun c : Cell n => c.1.val/n=band.val ∧ c.2.val/n=stack.val)
    let f (x : Fin n × Fin n) : ↥target :=
      ⟨(packDigits n (band,x.1),packDigits n (stack,x.2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,packDigits_div band x.1,packDigits_div stack x.2⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro x y hxy
        have h₁ := (packDigits n).injective (congrArg (fun c : ↥target => c.val.1) hxy)
        have h₂ := (packDigits n).injective (congrArg (fun c : ↥target => c.val.2) hxy)
        have hx : x.1=y.1 := (Prod.ext_iff.mp h₁).2
        have hy : x.2=y.2 := (Prod.ext_iff.mp h₂).2
        exact Prod.ext hx hy
      · intro c
        obtain ⟨hr,hk⟩ : c.val.1.val/n=band.val ∧ c.val.2.val/n=stack.val :=
          (Finset.mem_filter.mp c.property).2
        let r := (packDigits n).symm c.val.1
        let k := (packDigits n).symm c.val.2
        have hr' : r.1=band := Fin.ext (by simpa [r] using hr)
        have hk' : k.1=stack := Fin.ext (by simpa [k] using hk)
        refine ⟨(r.2,k.2),?_⟩
        apply Subtype.ext
        change (packDigits n (band,r.2),packDigits n (stack,k.2)) = c.val
        rw [←hr',←hk']
        exact Prod.ext ((packDigits n).apply_symm_apply c.val.1)
          ((packDigits n).apply_symm_apply c.val.2)
    let e := Equiv.ofBijective f hbij
    have hl := (Grid.boxClassified split band stack a b).reindex e
    convert hl using 1
    funext c
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective c
    change boardProject split ((f (i,j)).val,packDigits n (a,b)) =
      Grid.project split band (e.symm (e (i,j))).1 stack (e.symm (e (i,j))).2 a b
    rw [e.symm_apply_apply]
    exact boardProject_pack split band i stack j a b

end OpenProblems.QEDE223

namespace OpenProblems.QEDE223

open SudokuResolution

def smallSide (n : ℕ) : ℕ := (n-1)/2

lemma sides_add (n : ℕ) : largeSide n + smallSide n = n := by
  unfold largeSide smallSide
  omega

def standardSplit (n : ℕ) : Fin n ≃ Latin.Index (largeSide n) (smallSide n) :=
  (finSumFinEquiv.trans (finCongr (sides_add n))).symm

lemma standardSplit_low {n : ℕ} (a : Fin n) (ha : a.val < largeSide n) :
    standardSplit n a = .inl ⟨a.val,ha⟩ := by
  apply (standardSplit n).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

theorem givenProjectsTrue {n : ℕ} [NeZero n] [NeZero (largeSide n)]
    [NeZero (smallSide n)] (g : SVar n) (hg : g ∈ hardGivens n) :
    boardProject (standardSplit n) g = .inl true := by
  rcases g with ⟨⟨R,C⟩,V⟩
  obtain ⟨⟨r,i⟩,rfl⟩ := (packDigits n).surjective R
  obtain ⟨⟨c,j⟩,rfl⟩ := (packDigits n).surjective C
  obtain ⟨⟨a,b⟩,rfl⟩ := (packDigits n).surjective V
  change (if (packDigits n (r,i)).val%n=0 ∧ (packDigits n (c,j)).val/n=0 then
    (packDigits n (r,i)).val/n < largeSide n ∧
       (packDigits n (c,j)).val < largeSide n ∧
       (packDigits n (a,b)).val =
         ((packDigits n (r,i)).val/n + (packDigits n (c,j)).val)%largeSide n
    else (packDigits n (a,b)).val =
      (((packDigits n (r,i)).val%n+(packDigits n (c,j)).val/n)%n)*n+
      (((packDigits n (r,i)).val/n+(packDigits n (c,j)).val%n)%n)) at hg
  simp only [packDigits_mod,packDigits_div] at hg
  rw [boardProject_pack]
  by_cases hc : i=0 ∧ c=0
  · obtain ⟨hi,hc⟩ := hc
    subst i c
    simp only [Fin.val_zero,true_and,packDigits_val,zero_mul,zero_add] at hg
    obtain ⟨hr,hj,hs⟩ := hg
    have hu : 0 < largeSide n := NeZero.pos _
    have hbnd : (r.val+j.val)%largeSide n < n :=
      (Nat.mod_lt _ hu).trans_le (Nat.sub_le _ _)
    have ha : a = 0 := by
      apply Fin.ext
      simp only [Fin.val_zero]
      by_contra! h
      have hmul := Nat.mul_le_mul_right n (show 1 ≤ a.val by omega)
      simp only [one_mul] at hmul
      omega
    subst a
    simp only [Fin.val_zero,zero_mul,zero_add] at hs
    have hb : b.val < largeSide n := hs ▸ Nat.mod_lt _ hu
    have h_eq : (⟨b.val,hb⟩ : Fin (largeSide n)) = ⟨r.val,hr⟩ + ⟨j.val,hj⟩ :=
      Fin.ext hs
    simp [Grid.project,standardSplit_low r hr,standardSplit_low j hj,
      standardSplit_low b hb,Latin.project,h_eq]
  · have hc' : ¬(i.val=0 ∧ c.val=0) :=
      fun h => hc ⟨Fin.ext h.1,Fin.ext h.2⟩
    rw [if_neg hc'] at hg
    have hs : packDigits n (a,b) = packDigits n (i+c,r+j) := by
      apply Fin.ext
      simpa only [packDigits_val,Fin.val_add] using hg
    obtain ⟨ha,hb⟩ := Prod.ext_iff.mp ((packDigits n).injective hs)
    change a=i+c at ha
    change b=r+j at hb
    simp [Grid.project,hc,ha,hb]

private theorem positiveAxiom {V P H I : Type*} [DecidableEq V] [DecidableEq P]
    [Fintype P] [Fintype H] (substitute : V → Atom P H) (f : I→V)
    (hf : Classified (substitute ∘ f)) (C : Finset (V × Bool))
    (hC : ∀ i, (f i,true) ∈ C) : CriticalAxiom substitute C := by
  rcases hf.coverage with hall | ⟨p,hp⟩
  · left
    intro e
    obtain ⟨i,hi⟩ := hall e
    exact ⟨(f i,true),hC i,hi⟩
  · right
    refine ⟨p,?_⟩
    intro e hno
    exact hp e fun i => hno (f i,true) (hC i)

private theorem negativeAxiom {V P H I : Type*} [DecidableEq V] [DecidableEq P]
    [Fintype P] [Fintype H] (substitute : V → Atom P H) (f : I→V)
    (hf : Classified (substitute ∘ f)) {i j : I} (hne : i ≠ j) :
    CriticalAxiom substitute ({(f i,false),(f j,false)} : Finset (V × Bool)) := by
  left
  intro e
  by_cases hi : evalProjected substitute (matchingBit e) (f i) = false
  · exact ⟨(f i,false),by simp,hi⟩
  · have hit : evalProjected (substitute ∘ f) (matchingBit e) i = true := by
      simpa [evalProjected] using hi
    have hj : evalProjected substitute (matchingBit e) (f j) = false := by
      by_contra! h
      have hjt : evalProjected (substitute ∘ f) (matchingBit e) j = true := by
        simpa [evalProjected] using h
      exact hne (hf.unique e i j hit hjt)
    exact ⟨(f j,false),by simp,hj⟩

theorem hardGivens_critical {n : ℕ} [NeZero n] [NeZero (largeSide n)]
    [NeZero (smallSide n)] (C : Clause n) :
    C ∈ sud n (hardGivens n) → CriticalAxiom (boardProject (standardSplit n)) C := by
  classical
  intro hC
  unfold sud at hC
  rcases hC with (((⟨x,hx,rfl⟩ | ⟨c,rfl⟩) | ⟨c,v,w,hne,rfl⟩) |
    ⟨U,hU,c,hc,c',hc',hne,v,rfl⟩) | ⟨U,hU,v,rfl⟩
  · left
    intro e
    exact ⟨(x,true),by simp,by simp [evalProjected,givenProjectsTrue x hx]⟩
  · exact positiveAxiom _ (fun v => (c,v)) (boardCellLine _ c) _
      (fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  · exact negativeAxiom _ (fun v => (c,v)) (boardCellLine _ c) hne
  · exact negativeAxiom (boardProject (standardSplit n)) (fun c : ↥U => (c.val,v)) (boardUnitLine (standardSplit n) U hU v)
      (i:=⟨c,hc⟩) (j:=⟨c',hc'⟩) (fun h => hne (congrArg Subtype.val h))
  · exact positiveAxiom (boardProject (standardSplit n)) (fun c : ↥U => (c.val,v)) (boardUnitLine (standardSplit n) U hU v) _
      (fun c => Finset.mem_image.mpr ⟨c.val,c.property,rfl⟩)

end OpenProblems.QEDE223

namespace SudokuResolution

/-- Convert the explicit integer exponential bound into the board's
real-valued exponent. -/
theorem boardExponent {n len : ℕ} (hn : 400000000000000000000 ≤ n)
    (bound : 40000^((n-1)/2/100000) ≤ 39999^((n-1)/2/100000)*len) :
    (2:ℝ)^((n:ℝ)^(1/2:ℝ)) ≤ (len:ℝ) := by
  let t := (n-1)/2/100000
  let q := t/40000
  have hqmul : 40000*q ≤ t := by omega
  have hlin : n ≤ 20000000000*q := by
    dsimp [t,q]
    omega
  have hq : 20000000000 ≤ q := by omega
  have hsquare : n ≤ q^2 := hlin.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right q hq)
  have hc : (n:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast hsquare
  have hsq := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)) hc (by norm_num : 0 ≤ (1/2:ℝ))
  have hsqrt : (n:ℝ)^(1/2:ℝ) ≤ (q:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0 ≤ (q:ℝ))] at hsq
    norm_num at hsq
    exact hsq
  let ρ := (40000:ℝ)/39999
  have hr : 1 ≤ ρ := by norm_num [ρ]
  have hrpow : 2 ≤ ρ^40000 := by
    have hh := one_add_mul_le_pow (a:=ρ-1) (show (-2:ℝ) ≤ ρ-1 by norm_num [ρ]) 40000
    rw [show 1+(ρ-1)=ρ by simp] at hh
    exact (show (2:ℝ) ≤ 1+(40000:ℝ)*(ρ-1) by norm_num [ρ]).trans hh
  have hL : ρ^t ≤ len := by
    change ((40000:ℝ)/39999)^t ≤ (len:ℝ)
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : 0 < (39999:ℝ)^t)).mpr
    have hb' : (40000:ℝ)^t ≤ (39999:ℝ)^t*(len:ℝ) := by
      exact_mod_cast bound
    simpa [mul_comm] using hb'
  calc
    _ ≤ (2:ℝ)^(q:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
    _ = (2:ℝ)^q := Real.rpow_natCast _ _
    _ ≤ (ρ^40000)^q := pow_le_pow_left₀ (by norm_num) hrpow _
    _ = ρ^(40000*q) := (pow_mul _ _ _).symm
    _ ≤ ρ^t := pow_le_pow_right₀ hr hqmul
    _ ≤ _ := hL

end SudokuResolution

namespace OpenProblems.QEDE223

open SudokuResolution

theorem hardGivens_resolution {n : ℕ} (hN : 400000000000000000000 ≤ n)
    (L : List (Clause n)) (hL : IsRefutation (sud n (hardGivens n)) L) :
    (2:ℝ)^((n:ℝ)^(1/2:ℝ)) ≤ (L.length:ℝ) := by
  let m := smallSide n
  let g := largeSide n-m
  have hg : g=1 ∨ g=2 := by dsimp [g,m,largeSide,smallSide]; omega
  have hcard : m+g=largeSide n := by dsimp [m,g,largeSide,smallSide]; omega
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (largeSide n) := ⟨by unfold largeSide; omega⟩
  letI : NeZero (smallSide n) := ⟨by unfold smallSide; omega⟩
  apply boardExponent hN
  have hb : 40000^(m/100000) ≤ 39999^(m/100000)*L.length :=
    bound_refutation (P:=Fin (largeSide n)) (H:=Fin (smallSide n))
      m g (by simp [m]) (by simpa using hcard.symm) hg
      (by dsimp [m,smallSide]; omega) (boardProject (standardSplit n))
      (sud n (hardGivens n)) hardGivens_critical L hL
  exact hb

end OpenProblems.QEDE223

namespace OpenProblems.QEDE223

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def outputBit (n i : ℕ) : Bool :=
  let d := n*n
  let row := i/d/d
  let col := i/d%d
  let symbol := i%d
  let u := largeSide n
  if row%n = 0 ∧ col/n = 0 then
    decide (row/n < u) && decide (col < u) && decide (symbol = (row/n+col)%u)
  else
    decide (symbol = ((row%n+col/n)%n)*n+(row/n+col%n)%n)

def expand (xs ys : List Bool) : List Bool :=
  xs.flatMap fun _ => ys

lemma length_expand (xs ys : List Bool) : (expand xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [expand]
  | cons h t ih =>
    have ht : (t.flatMap fun _ => ys).length = t.length * ys.length := ih
    simp [expand, Nat.succ_mul, Nat.add_comm, ht]

def counterSpace (xs : List Bool) : List Bool :=
  expand xs (expand xs (expand xs (expand xs (expand xs (expand xs [false])))))

lemma length_counterSpace (xs : List Bool) : (counterSpace xs).length = xs.length^6 := by
  simp only [counterSpace,length_expand,List.length_cons,List.length_nil,zero_add,mul_one]
  ring

def hardOutput (xs : List Bool) : List Bool :=
  (List.range (counterSpace xs).length).map (outputBit xs.length)

@[fun_prop] theorem poly_and_comp {α : Type} [Coding α] {f g : α → Bool}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x && g x) :=
  Poly.comp Poly.bool_and (Poly.pair hf hg)

@[fun_prop] theorem poly_mod {α : Type} [Coding α] {f g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x % g x) :=
  Poly.comp (Poly.of_program PolyProgram.natMod) (Poly.pair hf hg)

@[fun_prop] theorem poly_div {α : Type} [Coding α] {f g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp (Poly.of_program PolyProgram.natDiv) (Poly.pair hf hg)

@[fun_prop] theorem poly_largeSide : Poly largeSide := by
  unfold largeSide
  fun_prop

@[fun_prop] theorem poly_outputBit : Poly (fun p : ℕ × ℕ => outputBit p.1 p.2) := by
  unfold outputBit
  dsimp only
  apply Poly.ite_prop
  · have hand (a b : Prop) [Decidable a] [Decidable b] :
        decide (a ∧ b) = (decide a && decide b) := by
      by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
    simp_rw [hand]
    fun_prop
  · fun_prop
  · fun_prop

@[fun_prop] theorem poly_expand : Poly (fun p : List Bool × List Bool => expand p.1 p.2) := by
  unfold expand
  apply Poly.list_flatMap
  · exact Poly.comp Poly.snd Poly.fst
  · exact Poly.fst

theorem hardOutput_poly : Poly hardOutput := by
  unfold hardOutput counterSpace
  apply Poly.list_map
  · exact Poly.comp poly_outputBit (Poly.pair (Poly.comp Poly.list_length Poly.fst) Poly.snd)
  · apply Poly.comp Poly.list_indices
    fun_prop

theorem hardOutput_Turing : PolyTimeFn hardOutput := by
  let pack := BooleanLists.packProgram
  let unpack := BooleanLists.unpackProgram
  exact ⟨((pack.comp hardOutput_poly.program).comp unpack).stock⟩

theorem hardOutput_givens (n : ℕ) (hn : 0 < n) :
    givens n (hardOutput (List.replicate n true)) = hardGivens n := by
  ext g
  rcases g with ⟨⟨r,c⟩,v⟩
  let d := n*n
  let rc := r.val*d+c.val
  let i := rc*d+v.val
  have hr : r.val < d := by simpa [d,pow_two] using r.isLt
  have hc : c.val < d := by simpa [d,pow_two] using c.isLt
  have hv : v.val < d := by simpa [d,pow_two] using v.isLt
  have hrc : rc < d^2 := bound_digit_pair hr hc
  have hi : i < n^6 := by
    have hmul := Nat.mul_le_mul_right d (show rc+1 ≤ d^2 by omega)
    rw [Nat.add_mul,one_mul] at hmul
    have hd : d^2*d = n^6 := by dsimp [d]; ring
    rw [hd] at hmul
    dsimp [i]
    omega
  change (hardOutput (List.replicate n true)).getD
    ((r.val*n^2+c.val)*n^2+v.val) false = true ↔ _
  rw [show (r.val*n^2+c.val)*n^2+v.val = i by simp [i,rc,d,pow_two]]
  have hout : (hardOutput (List.replicate n true)).getD i false = outputBit n i := by
    simp [hardOutput,length_counterSpace,List.getD,hi]
  rw [hout]
  unfold outputBit
  have hq : i/d = rc := digit_quot hv
  have hm : i%d = v.val := digit_rem hv
  have hrcq : rc/d = r.val := digit_quot hc
  have hrcm : rc%d = c.val := digit_rem hc
  change (if i/d/d%n = 0 ∧ (i/d%d)/n = 0 then _ else _) = true ↔ _
  rw [hq,hm,hrcq,hrcm]
  change _ ↔ (if r.val % n = 0 ∧ c.val / n = 0 then
    r.val / n < largeSide n ∧ c.val < largeSide n ∧
      v.val = (r.val / n + c.val) % largeSide n
    else v.val = ((r.val % n + c.val / n) % n)*n + (r.val / n + c.val % n) % n)
  split <;> simp [*,and_assoc]

end OpenProblems.QEDE223

namespace OpenProblems.QEDE223

theorem _root_.solution : Claim := by
  refine ⟨hardOutput,hardOutput_Turing,1/2,by norm_num,400000000000000000000,?_⟩
  intro n hN hn
  rw [hardOutput_givens n (by omega)]
  exact ⟨hardGivens_partial n,hardGivens_unsatisfiable (by omega),fun L hL =>
    hardGivens_resolution hN L hL⟩

end OpenProblems.QEDE223
