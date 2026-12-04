-- Prove2me | solution 1 for TwinWidthI.BallGraph.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T12:36:15.737554+00:00
-- url     : https://prove2.me/submissions/ade9ddde-bb79-49cb-9fa1-9c200c9173f1

import Definitions.hex_a6.hex_18.Def_TwinWidthI_BallGraph_Setting
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Maps

section

open Finset TwinWidthI.BoolWidth TwinWidthI.BallGraph

namespace KingProof
variable {V : Type*} [Fintype V] [DecidableEq V]
private abbrev Part (V : Type*) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)
variable {L : Type*} [DecidableEq L]
private def fiber (f : V → L) (a : L) := univ.filter fun x => f x = a
private def partition (f : V → L) : Part V := by
  letI : DecidableRel (Setoid.ker f).r := fun x y => decEq (f x) (f y)
  exact Finpartition.ofSetoid (Setoid.ker f)
private lemma parts (f : V → L) : (partition f).parts = univ.image (fun x => fiber f (f x)) := by
  change (univ.image fun x => univ.filter (fun y => f x = f y)) = _
  simp only [fiber, eq_comm]
omit [DecidableEq V] in
private lemma mem_fiber (f : V → L) (a : L) (v : V) : v ∈ fiber f a ↔ f v = a := by simp [fiber]
private lemma mem_parts (f : V → L) (X : Finset V) :
    X ∈ (partition f).parts ↔ ∃ x, X = fiber f (f x) := by simp [parts, eq_comm]
private lemma injective_bot (f : V → L) (hf : Function.Injective f) : partition f = ⊥ := by
  ext X : 2
  rw [mem_parts, Finpartition.mem_bot_iff]
  have h (x : V) : fiber f (f x) = {x} := by ext y; simp [fiber,hf.eq_iff]
  simp [h, eq_comm]
private lemma same_partition (f g : V → L) (h : ∀ x y, f x = f y ↔ g x = g y) : partition f = partition g := by
  ext X : 2
  simp only [mem_parts]
  have e (x : V) : fiber f (f x) = fiber g (g x) := by ext y; simp [mem_fiber, h]
  simp only [e]

private def Good (H : SimpleGraph V) (t : ℕ) (Q : Part V) : Prop :=
  ∃ (N : ℕ) (P : Fin (N+1) → Part V), P 0 = Q ∧ (P (Fin.last N)).parts.card ≤ 1 ∧
    (∀ i : Fin N, IsMergeStep (P i.castSucc) (P i.succ)) ∧ ∀ i, IsRedDPartition H (P i) t
private lemma good_end {H : SimpleGraph V} {t : ℕ} {P : Part V} (hc : P.parts.card ≤ 1)
    (hd : IsRedDPartition H P t) : Good H t P :=
  ⟨0, fun _ => P, rfl, hc, Fin.elim0, fun _ => hd⟩
private lemma good_step {H : SimpleGraph V} {t : ℕ} {P Q : Part V} (hm : P = Q ∨ IsMergeStep P Q)
    (hd : IsRedDPartition H P t) (hq : Good H t Q) : Good H t P := by
  rcases hm with rfl | hm
  · exact hq
  obtain ⟨N,F,h0,hl,hs,hw⟩ := hq
  refine ⟨N+1, Fin.cons P F, rfl, ?_, ?_, ?_⟩
  · exact hl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h0] using hm
    · rw [Fin.castSucc_succ]
      exact hs j
  · exact Fin.cases hd hw

private lemma relabel (f : V → L) (a b : L) (hab : a ≠ b) :
    let g := fun x => if f x = b then a else f x
    partition f = partition g ∨ IsMergeStep (partition f) (partition g) := by
  classical
  dsimp only
  let g := fun x => if f x = b then a else f x
  change partition f = partition g ∨ IsMergeStep (partition f) (partition g)
  by_cases ha : ∃ x, f x = a
  · by_cases hb : ∃ x, f x = b
    · right
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      have ha' := (mem_parts f (fiber f a)).2 ⟨u, by rw [hu]⟩
      have hb' := (mem_parts f (fiber f b)).2 ⟨v, by rw [hv]⟩
      have ne : fiber f a ≠ fiber f b := by
        intro e
        have h := (mem_fiber f a u).2 hu
        rw [e,mem_fiber] at h
        exact hab (hu.symm.trans h)
      have merged : fiber g a = fiber f a ∪ fiber f b := by
        ext x; simp only [mem_fiber, mem_union, g]; split <;> simp_all
      have fixed (c : L) (hc : c ≠ a) (hc' : c ≠ b) : fiber g c = fiber f c := by
        ext x; simp only [mem_fiber, g]; split <;> simp_all [Ne.symm hc, Ne.symm hc']
      refine ⟨_, ha', _, hb', ne, ?_⟩
      ext Z
      simp only [mem_parts,mem_insert,mem_erase]
      constructor
      · rintro ⟨x,rfl⟩
        by_cases hx : f x = b
        · left; simpa [g,hx] using merged
        by_cases hy : f x = a
        · left; simpa [g,hx,hy,hab] using merged
        have gx : g x = f x := if_neg hx
        rw [gx, fixed _ hy hx]
        have hne (c : L) (hc : f x ≠ c) : fiber f (f x) ≠ fiber f c := by
          intro e; have h := (mem_fiber f (f x) x).2 rfl
          rw [e,mem_fiber] at h; exact hc h
        exact Or.inr ⟨hne _ hx,hne _ hy, x,rfl⟩
      · rintro (rfl | ⟨hZb,hZa,x,rfl⟩)
        · exact ⟨u, by simpa [g,hu,hab] using merged.symm⟩
        · have xa : f x ≠ a := fun h => hZa (congrArg (fiber f) h)
          have xb : f x ≠ b := fun h => hZb (congrArg (fiber f) h)
          have gx : g x = f x := if_neg xb
          exact ⟨x, by rw [gx, fixed _ xa xb]⟩
    · left; apply same_partition; intro x y
      have nb (z : V) : f z ≠ b := fun h => hb ⟨z,h⟩
      simp [g,nb]
  · left; apply same_partition; intro x y
    have na (z : V) : f z ≠ a := fun h => ha ⟨z,h⟩
    have nx := na x
    have ny := na y
    dsimp [g]; split <;> split <;> grind

private abbrev Point (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

private def lower (j : Fin d) (p : Point d) : Point d := Function.update p j (p j - 1)

-- The points in `todo` still have their original labels in layer one.
private def mark (j : Fin d) (todo : Finset (Point d)) (p : Point d) : Point d :=
  if p j = 1 ∧ p ∉ todo then lower j p else p

private lemma mark_coord (j i : Fin d) (t : Finset (Point d)) (p : Point d) :
    p i = mark j t p i ∨ (p i = 1 ∧ mark j t p i = 0) := by
  by_cases h : p j = 1 ∧ p ∉ t
  · by_cases e : i = j
    · subst i; simp [mark, h, lower]
    · simp [mark, h, lower, e]
  · simp [mark, h]

private lemma lower_ne (j : Fin d) (p b : Point d) (hp : p j = 1) (hb : b j = 1) :
    lower j p ≠ b := by
  intro eq
  have := congrFun eq j
  simp [lower, hp, hb] at this

private lemma mark_step (j : Fin d) (t : Finset (Point d)) (b : Point d)
    (ht : b ∉ t) (hb : b j = 1) (p : Point d) :
    mark j t p = if mark j (insert b t) p = b then lower j b else mark j (insert b t) p := by
  by_cases e : p = b
  · subst p; simp [mark, ht, hb]
  · by_cases h : p j = 1 ∧ p ∉ t
    · have hi : p j = 1 ∧ p ∉ insert b t := ⟨h.1, by simp [e, h.2]⟩
      simp [mark, h, hi, lower_ne j p b h.1 hb]
    · simp [mark, h, e]

private def Near (H : SimpleGraph V) (f : V → Point d) :=
  ∀ x y, H.Adj x y → ∀ i, f x i ≤ f y i + 1 ∧ f y i ≤ f x i + 1

private lemma width (H : SimpleGraph V) (f : V → Point d) (hf : Near H f)
    (j : Fin d) (t : Finset (Point d)) :
    IsRedDPartition H (partition (mark j t ∘ f)) (2 * (3^d - 1)) := by
  classical
  let g := mark j t ∘ f
  intro X hX
  obtain ⟨u,rfl⟩ := (mem_parts g X).1 hX
  let start : Point d := fun i => g u i - 1
  let label (z : Fin d → Fin 3) := mark j t (fun i => start i + (z i).val)
  let candidates := univ.image (fun z => fiber g (label z))
  apply le_trans (card_le_card (t := candidates) ?_)
  · have hp : 3 ≤ 3^d := by
      cases d with
      | zero => exact j.elim0
      | succ d => rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 3) (n := d); omega
    have hc : candidates.card ≤ 3^d := by
      simpa [candidates, Fintype.card_fun] using
        (card_image_le (s := univ) (f := fun z => fiber g (label z)))
    omega
  · intro Y hY
    obtain ⟨hY,_,x,hx,y,hy,hxy⟩ := mem_filter.1 hY
    obtain ⟨v,rfl⟩ := (mem_parts g Y).1 hY
    have ex := (mem_fiber g _ x).1 hx
    have ey := (mem_fiber g _ y).1 hy
    have box (i : Fin d) : start i ≤ f y i ∧ f y i < start i + 3 := by
      have near := hf x y hxy i
      have same : mark j t (f x) i = g u i := congrFun ex i
      have hc := mark_coord j i t (f x)
      dsimp only [start]; omega
    let z (i : Fin d) : Fin 3 := ⟨f y i - start i, by have := box i; omega⟩
    have recovers : (fun i => start i + (z i).val) = f y := by
      funext i; have := box i; dsimp [z]; omega
    refine mem_image.2 ⟨z, mem_univ _, congrArg (fiber g) ?_⟩
    calc label z = mark j t (f y) := congrArg (mark j t) recovers
         _ = g v := ey

omit [Fintype V] [DecidableEq V] in
private lemma lower_near (H : SimpleGraph V) (f : V → Point d) (hf : Near H f) (j : Fin d) :
    Near H (lower j ∘ f) := by
  intro x y h i
  have hxy := hf x y h i
  by_cases e : i = j
  · subst i; simp only [Function.comp_apply, lower, Function.update_self]; omega
  · simpa [lower, e] using hxy

private lemma last_kernel (j : Fin d) (p q : Point d) :
    mark j ∅ p = mark j ∅ q ↔ lower j p = lower j q := by
  have coord (a : Point d) (i : Fin d) : mark j ∅ a i =
      if i = j ∧ a j = 1 then 0 else a i := by
    by_cases e : i = j <;> by_cases h : a j = 1 <;> simp [mark, lower, e, h]
  rw [funext_iff, funext_iff]
  constructor <;> intro h i <;> specialize h i <;> rw [coord, coord] at * <;>
    by_cases e : i = j
  all_goals first
    | subst i; simp only [lower, Function.update_self, true_and] at *; split_ifs at * <;> omega
    | simpa [lower, e] using h

private lemma sweep (H : SimpleGraph V) (f : V → Point d) (hf : Near H f) (j : Fin d)
    (next : Good H (2 * (3^d - 1)) (partition (lower j ∘ f))) :
    Good H (2 * (3^d - 1)) (partition f) := by
  classical
  let layer := (univ.image f).filter fun p => p j = 1
  have run (t : Finset (Point d)) (ht : ∀ p ∈ t, p j = 1) :
      Good H (2 * (3^d - 1)) (partition (mark j t ∘ f)) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [same_partition (mark j ∅ ∘ f) (lower j ∘ f) (fun x y => last_kernel j (f x) (f y))]
      exact next
    | @insert b t hb ih =>
      have eb := ht b (mem_insert_self b t)
      apply good_step _ (width H f hf j (insert b t)) (ih (fun p hp => ht p (mem_insert_of_mem hp)))
      have step := relabel (mark j (insert b t) ∘ f) (lower j b) b (lower_ne j b b eb eb)
      simpa only [Function.comp_def, mark_step j t b hb eb] using step
  have initial : mark j layer ∘ f = f := by
    funext x
    have mem : f x ∈ univ.image f := mem_image_of_mem f (mem_univ x)
    simp [Function.comp_apply, mark, layer, mem]
  simpa only [initial] using run layer (fun _ hp => (mem_filter.1 hp).2)

private lemma finish (H : SimpleGraph V) (b : Point d) (f : V → Point d)
    (hf : Near H f) (hb : ∀ x i, f x i ≤ b i) :
    Good H (2 * (3^d - 1)) (partition f) := by
  classical
  by_cases existsPos : ∃ j, 0 < b j
  · obtain ⟨j, hj⟩ := existsPos
    apply sweep H f hf j
    apply finish H (lower j b) (lower j ∘ f) (lower_near H f hf j)
    intro x i
    have h := hb x i
    by_cases e : i = j
    · subst i; simp only [Function.comp_apply, lower, Function.update_self]; omega
    · simpa [lower, e] using h
  · have zero (x : V) : f x = fun _ => 0 := by
      funext i; have h := hb x i
      have hz : ¬0 < b i := fun pos => existsPos ⟨i, pos⟩
      omega
    have onlyPart (X : Finset V) (hX : X ∈ (partition f).parts) : X = fiber f (fun _ => 0) := by
      obtain ⟨x,rfl⟩ := (mem_parts f X).1 hX
      rw [zero x]
    apply good_end
    · apply le_trans (card_le_card (t := {fiber f (fun _ => 0)}) ?_) (by simp)
      exact fun X hX => mem_singleton.2 (onlyPart X hX)
    · intro X hX
      apply le_trans (Nat.le_of_eq (card_eq_zero.mpr ?_)) (Nat.zero_le _)
      apply eq_empty_iff_forall_notMem.mpr
      intro Y hY
      obtain ⟨hY, ne, _⟩ := mem_filter.1 hY
      exact ne ((onlyPart Y hY).trans (onlyPart X hX).symm)
termination_by ∑ i, b i
decreasing_by
  apply sum_lt_sum
  · intro i _; by_cases eq : i = j <;> simp [lower, eq]
  · exact ⟨j, mem_univ _, by simp [lower]; omega⟩

end KingProof

theorem solution (d n : ℕ) (S : Finset (Fin d → Fin n)) (H : SimpleGraph S)
    (hH : H ≤ (kingGraph d n).induce (S : Set (Fin d → Fin n))) :
    RedTwinWidthLE H (2 * (3 ^ d - 1)) := by
  let f (x : S) (i : Fin d) : ℕ := (x.val i).val
  have near : KingProof.Near H f := by
    intro x y h i
    have adj : (kingGraph d n).Adj x.val y.val := hH h
    have bound := abs_le.mp (adj.2 i)
    dsimp [f]; omega
  have result := KingProof.finish H (fun _ => n) f near (fun x i => (x.val i).isLt.le)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => Fin.ext (congrFun h i))
  rw [KingProof.injective_bot f inj] at result
  exact result
