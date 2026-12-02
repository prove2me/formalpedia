-- Prove2me | solution 1 for FixedMachinePrec.subtrees_below_prefix_center
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T15:22:46.179093+00:00
-- url     : https://prove2.me/submissions/9f8673e9-03ca-4de1-8fa3-ba56eeaa6753
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_7e.hex_7c.Thm_FixedMachinePrec_center_prefix_global_description
import Theorems.hex_be.hex_7d.Thm_FixedMachinePrec_same_side_center_gap_descendants
import Theorems.hex_8d.hex_68.Thm_FixedMachinePrec_reversed_side_marks_and_subtrees

open FixedMachinePrec

private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]

private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩



private theorem gap_endpoint (marks : List ℕ) (hne : marks ≠ []) (endpt a b : ℕ)
    (h : (a,b) ∈ (0 :: (marks ++ [endpt])).zip (marks ++ [endpt])) : a ∈ marks ∨ b ∈ marks := by
  have aux (l : List ℕ) (u) (h : (a,b) ∈ (u::(l++[endpt])).zip (l++[endpt])) : a=u ∨ a∈l := by
    induction l generalizing u with
    | nil => simp_all
    | cons v l ih =>
      simp only [List.cons_append,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,_⟩ | ht
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr (ih v ht))
  cases marks with
  | nil => contradiction
  | cons v l =>
    simp only [List.cons_append,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|h
    · exact Or.inr (by simp)
    · exact Or.inl (List.mem_cons.mpr (aux l v h))

private theorem gap_smaller {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) (hm : 1 ≤ m)
    {marks : List ℕ} (hk : marks ≠ []) (hr : ∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) (A) (hA : A ∈ gaps S marks) : A.card < W.card := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hA
  obtain ⟨t,ht,he⟩ : ∃ t ∈ marks, t=a ∨ t=b := by
    rcases gap_endpoint marks hk (S.length+1) a b hab with h|h
    · exact ⟨a,h,Or.inl rfl⟩
    · exact ⟨b,h,Or.inr rfl⟩
  have hr' := hr t ht
  have idx : t-1 < S.length := by omega
  have lg := (hs.1 _ (List.getElem_mem idx)).1
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < S[t-1].card by omega)
  have mem (x i) (hi : i < S.length) (hx : x ∈ S.getD i ∅) : x ∈ W := hs.2.2.1 ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem hi,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩
  apply Finset.card_lt_card; apply (Finset.ssubset_iff_of_subset ?_).mpr
  · refine ⟨z,mem z _ idx (by simpa [List.getD_eq_getElem?_getD,idx] using hz),?_⟩
    intro hg
    obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hi,lo,up⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    have ht1 := slot_time hs.2.1 idx hz
    have ht2 := slot_time hs.2.1 hi' (x := z) (by simpa [List.getD_eq_getElem?_getD,hi'] using hzi)
    omega
  · intro x hx; obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    exact mem _ _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hx


set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (S₀ : List (Finset (Fin N))) (h₀ : IsFullSchedule prec m Finset.univ S₀)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
    IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → ∀ ext : Finset (Fin N),
    (∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) →
    let sep := fun L r => if r=0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e))  (several : 3 ≤ S₀.length)
    (normalized : List (Finset (Fin N))) (left right : List (Fin N)) (center : ℕ) :
    let seed := slotsBetween S₀ 0 S₀.length
    let finalSlot := S₀.getD (S₀.length-1) ∅
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
    let switched := Finset.univ \ weakPredCone flip finalSlot
    (seed = Finset.univ \ finalSlot) → (seed \ succCone flip finalSlot ⊆ switched) →
    (∀ x ∈ switched, localTime S₀ x < S₀.length) →
    IsPriorityList prec seed (left++right) → left.toFinset = I → right.toFinset = seed \ I →
    left.Pairwise (fun x y => rank x < rank y) → right.Pairwise (fun x y => rank x < rank y) →
    IsNormalized prec m seed (left++right) normalized → IsFullSchedule prec m Finset.univ (normalized++[finalSlot]) →
    Separates prec normalized I center → Separates flip normalized.reverse (seed \ I) (normalized.length+1-center) →
    let F := family prec rank m
    let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
    let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
    let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
    let atom := layer 1
    let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
    let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
    ∃ S marks, IsFullSchedule prec m seed S ∧ center ∈ marks ∧
      marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
      slotsBetween S 0 center = slotsBetween normalized 0 center ∧
      (∀ t ∈ marks, t ≠ center → cut seed S t) ∧
      ∀ A ∈ gaps S marks, A.Nonempty → (A.card=m ∧ IsAntichainSet prec A) ∨
        (m < A.card ∧ A.card < seed.card ∧ ∃ D : Finset (Finset (Fin N)), A ∈ D ∧
          (∀ X ∈ D, node X) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)) := by
  classical
  let seed := slotsBetween S₀ 0 S₀.length
  let finalSlot := S₀.getD (S₀.length-1) ∅
  let I := seed ∩ predCone prec finalSlot
  dsimp only
  intro cover switchCover switchPast priority leftSet rightSet leftRank rightRank normal whole sep dual
  let F := family prec rank m
  let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
  let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
    Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
    (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
    (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
  let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
    charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
  let atom := layer 1
  let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
        a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
        ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
          (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
          (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
        ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
          (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
          (∀ x ∈ Z, q ≤ τ x) ∧
          ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
            (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
           ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
            (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
            (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
            (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
  let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
        ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
         (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
        ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
        (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
        (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
        ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                 (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
         ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
           (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
           (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
           (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
  let A := slotsBetween normalized 0 center
  let J := normalized.getD (center-1) ∅
  obtain ⟨global,feas,high⟩ := center_prefix_global_description prec hm hp normalized finalSlot seed center normal.1 whole cover sep
  change IsFullSchedule prec m Finset.univ (normalized++[finalSlot]) at whole
  change seed = Finset.univ \ finalSlot at cover
  change A = predCone prec J ∪ (predCone prec finalSlot \ weakSuccCone prec J) at global
  have dom : unionSlots normalized = seed := normal.1.2.2.1
  have timeBound {x} (hx : x ∈ seed) : 1 ≤ localTime normalized x ∧ localTime normalized x ≤ normalized.length := by
    obtain ⟨i,hi,h⟩ := location (s := normalized) (x := x) (dom ▸ hx)
    have := slot_time normal.1.2.1 hi h;omega
  have atSlot : 1 ≤ center ∧ center ≤ normalized.length := ⟨sep.2.1,sep.2.2.1⟩
  have ci : center-1 < normalized.length := by omega
  have lastCard : finalSlot.card=m := by
    have i : S₀.length-1 < S₀.length := by omega
    simpa only [finalSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some] using (h₀.1 _ (List.getElem_mem i)).1
  have cCard : J.card=m := by simpa only [J,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some] using (normal.1.1 _ (List.getElem_mem ci)).1
  have atomic (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ atom :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom a,ha,le_rfl,rfl⟩)
  have groupedOne {X} (hh cc : ℕ) (pos : 1 ≤ hh) (hX : X ∈ F 1) : grouped hh cc X := by
    obtain ⟨f,hv,hl,he⟩ := (Finset.mem_filter.mp hX).2
    exact ⟨X,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hv,hl.trans pos,he⟩),[],Or.inl le_rfl,by simp,rfl⟩
  let Q := Finset.univ \ predCone prec finalSlot
  have qgroup : grouped (m+4) 2 Q := groupedOne _ _ (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.pred finalSlot) : Formula N).compl,lastCard,le_rfl,rfl⟩)
  have emptyGroup : grouped 2 1 ∅ := groupedOne _ _ (by decide) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom .empty,trivial,le_rfl,rfl⟩)
  let τ (x : Fin N) := if x ∈ seed then localTime normalized x else normalized.length+1
  have bound (x) : 1 ≤ τ x := by
    by_cases h : x ∈ seed
    · simpa [τ,h] using (timeBound h).1
    · simp [τ,h]
  have tm (x) : x ∈ A ↔ τ x < center := by
    simp only [A,between_mem normal.1.2.1,show unionSlots normalized=seed from normal.1.2.2.1];by_cases h : x∈seed
    · simp [h,τ,localTime]
    · simp [h,τ];omega
  have inc {x y} (hx : x ∈ seed) (hy : y ∈ seed) (h : prec x y) : τ x < τ y := by
    obtain ⟨i,hi,xi⟩ := location (s := normalized) (x := x) (dom ▸ hx)
    obtain ⟨j,hj,yj⟩ := location (s := normalized) (x := y) (dom ▸ hy)
    simp only [τ,if_pos hx,if_pos hy,slot_time normal.1.2.1 hi xi,slot_time normal.1.2.1 hj yj];exact Nat.succ_lt_succ (normal.1.2.2.2 _ _ hi hj _ _ xi yj h)
  have cj {x} (hx : x ∈ J) : x ∈ seed ∧ τ x=center := by
    have h : x ∈ normalized[center-1] := by simpa [J,List.getD_eq_getElem?_getD,ci] using hx
    have mem : x ∈ seed := (show unionSlots normalized=seed from normal.1.2.2.1) ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ci,h⟩
    exact ⟨mem,by simp only [τ,if_pos mem,slot_time normal.1.2.1 ci h];exact Nat.sub_add_cancel atSlot.1⟩
  have predSeed {x} (hx : x ∈ predCone prec finalSlot) : x ∈ seed := by
    rw [cover];obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (whole.1 _ (by simp)).2 x h y hy hxy⟩
  have predC (x) (hx : x ∈ predCone prec J) : τ x < center := by rw [← tm];exact global ▸ Finset.mem_union_left _ hx
  have cWeak (x) (hx : x ∈ weakSuccCone prec J) : center ≤ τ x := by
    by_cases seedx : x ∈ seed
    · rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp h).2;exact (cj hz).2 ▸ (inc (cj hz).1 seedx hzx).le
      · exact ((cj h).2).ge
    · simp [τ,seedx];omega
  have nodeA : node A := by
    refine ⟨τ,0,0,center,normalized.length+1,predCone prec finalSlot,le_rfl,atSlot.1,by omega,?_,Q,qgroup,predCone prec J,atomic (.pred J) cCard,∅,atomic .empty trivial,?_,?_,predC,by simp,?_,Finset.univ,atomic .univ trivial,predCone prec finalSlot,atomic (.pred finalSlot) lastCard,weakSuccCone prec J,atomic (.weakSucc J) cCard,?_,?_,?_,cWeak,Or.inl ⟨∅,emptyGroup,?_,?_⟩⟩
    · intro x;rw [tm];have := bound x;omega
    · simp [Q]
    · intro x h;have xa := (Finset.mem_sdiff.mp h).1
      exact high x xa (fun hI => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hI).2)
    · intro x _ h;have := bound x;omega
    · simp
    · intro x _;exact bound x
    · intro x hx;have mem := predSeed hx;have := (timeBound mem).2;simp [τ,mem];omega
    · simp
    · intro x hx cx;have mem := predSeed hx
      have hI : x ∈ I := Finset.mem_inter.mpr ⟨mem,hx⟩
      rcases cx.eq_or_lt with e|lt
      · obtain ⟨i,hi,hx'⟩ := location (s := normalized) (x := x) (dom ▸ mem)
        have h := slot_time normal.1.2.1 hi hx';simp [τ,mem] at e
        have ei : i=center-1 := by clear * - h e;omega
        exact Finset.mem_union_right _ (by simpa only [J,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ci,Option.getD_some,ei] using hx')
      · exact Finset.mem_union_left _ (sep.2.2.2.2 x hI (by simpa [τ,mem] using lt))
  obtain ⟨S,marks,hs,head,order,range,centerPref,cuts,gaps⟩ := reversed_side_marks_and_subtrees m prec hm hp rank hr S₀ h₀ walk several normalized left right center cover switchCover switchPast priority leftSet rightSet leftRank rightRank normal whole sep dual
  have mc : center ∈ marks := List.mem_of_mem_head? (by simp [head])
  refine ⟨S,marks,hs,mc,order,range,centerPref,cuts,?_⟩
  intro G hG ne;by_cases e : G=A
  · subst G
    have count := full_count feas
    have len : (normalized.take (center-1)).length = center-1 := by simp;omega
    change A.card = _ at count;rw [len] at count
    have strict := gap_smaller hs (by omega) (show marks≠[] by rintro rfl;contradiction) range A hG
    by_cases big : m<A.card
    · obtain ⟨D,mem,certs,next⟩ := same_side_center_gap_descendants m prec hm hp rank hr S₀ h₀ walk several normalized left right center cover switchCover switchPast priority leftSet rightSet leftRank rightRank normal whole sep dual global feas high big
      exact Or.inr ⟨big,strict,D,mem,fun X h => by by_cases e : X=A;exact e ▸ nodeA;exact certs X h e,next⟩
    · have pos := Finset.card_pos.mpr ne
      have lengthOne : center-1 = 1 := by
        by_contra neq
        rcases Nat.eq_zero_or_pos (center-1) with h|h
        · rw [h,Nat.mul_zero] at count;omega
        · have := Nat.mul_le_mul_left m (show 2 ≤ center-1 by omega);omega
      have zpos : 0 < normalized.length := atSlot.1.trans atSlot.2
      have slot : A = normalized[0]'(zpos) := by
        ext x;rw [tm];constructor
        · intro h;have mem : x ∈ seed := by by_contra no;simp [τ,no] at h;omega
          obtain ⟨i,hi,xi⟩ := location (s := normalized) (x := x) (dom ▸ mem)
          have et := slot_time normal.1.2.1 hi xi;simp [τ,mem] at h
          have eq : i=0 := by clear * - et h lengthOne;omega
          simpa only [eq] using xi
        · intro h; have mem : x ∈ seed := (show unionSlots normalized=seed from normal.1.2.2.1) ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem (show 0 < normalized.length by omega),h⟩
          simp only [τ,if_pos mem,slot_time normal.1.2.1 zpos h];clear * - lengthOne;omega
      exact Or.inl ⟨by simpa [lengthOne] using count,slot ▸ (normal.1.1 _ (List.getElem_mem zpos)).2⟩
  · exact gaps G hG e ne
