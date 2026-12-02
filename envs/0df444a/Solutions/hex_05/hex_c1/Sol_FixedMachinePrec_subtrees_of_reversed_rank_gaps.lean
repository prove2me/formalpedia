-- Prove2me | solution 1 for FixedMachinePrec.subtrees_of_reversed_rank_gaps
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:38:38.238691+00:00
-- url     : https://prove2.me/submissions/6fd687a2-9ed3-47a1-8690-5e8af979d690
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator


import Theorems.hex_cd.hex_8d.Thm_FixedMachinePrec_descendants_of_switched_gap
import Theorems.hex_4d.hex_88.Thm_FixedMachinePrec_reversed_gap_boundary_indices
import Theorems.hex_b1.hex_6d.Thm_FixedMachinePrec_full_schedule_open_gap

open FixedMachinePrec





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

private theorem prefix_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) (r x) :
    x ∈ slotsBetween s 0 r ↔ x ∈ unionSlots s ∧ localTime s x < r := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,_,hlt⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ hlt⟩
  · rintro ⟨hu,ht⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,by omega,slot_time hd hi hx ▸ ht⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩

private theorem reversed_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {x} (hx : x ∈ unionSlots s) :
    localTime s.reverse x + localTime s x = s.length + 1 := by
  obtain ⟨i,hi,hx⟩ := location hx
  have hr : s.reverse.Pairwise Disjoint := List.pairwise_reverse.mpr (hd.imp fun h => h.symm)
  have hj : s.length-1-i < s.reverse.length := by simp;omega
  have he : s.length-1-(s.length-1-i) = i := by omega
  have hy : x ∈ s.reverse[s.length-1-i] := by simpa only [List.getElem_reverse,he] using hx
  rw [slot_time hr hj hy,slot_time hd hi hx]; omega

private theorem schedule_inc {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) {x y} (hx : x ∈ W) (hy : y ∈ W) (h : p x y) : localTime S x < localTime S y := by
  have dom : unionSlots S=W := hs.2.2.1
  obtain ⟨i,hi,xi⟩ := location (dom ▸ hx);obtain ⟨j,hj,yj⟩ := location (dom ▸ hy)
  rw [slot_time hs.2.1 hi xi,slot_time hs.2.1 hj yj];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ xi yj h)


private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩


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
    let E := unionSlots (normalized.drop center)
    let K := E ∩ (seed \ I)
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList flip E (A++B) ∧ IsNormalized flip m E (A++B) U) → IsFullSchedule flip m E U → U.length = (normalized.drop center).length →
      IsFullSchedule prec m seed (normalized.take center ++ U.reverse) →
      slotsBetween (normalized.take center ++ U.reverse) 0 center = slotsBetween normalized 0 center →
      let sep' := fun L t => if t=0 then L=∅ else Separates flip U L t
      (0::marks).Pairwise (· < ·) → (0::marks).getLast? = some last → sep' K last →
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates flip U (K.filter fun x => rr x ≤ k) t) →
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      let S := normalized.take center ++ U.reverse
      let actual := center :: (marks.reverse.map (fun q => normalized.length+1-q))
      ∀ A ∈ gaps S actual, A ≠ slotsBetween normalized 0 center → A.Nonempty → (A.card=m ∧ IsAntichainSet prec A) ∨

        (m < A.card ∧ A.card < seed.card ∧ ∃ D : Finset (Finset (Fin N)), A ∈ D ∧(∀ X ∈ D, node X) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G))   := by
  classical
  let seed := slotsBetween S₀ 0 S₀.length
  let finalSlot := S₀.getD (S₀.length-1) ∅
  let I := seed ∩ predCone prec finalSlot
  let flip := fun x y => prec y x
  let rr := fun x : Fin N => N+1-rank x
  dsimp only
  intro cover hsw hpast pri leftEq rightEq lr rR norm complete sep dual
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
  let E := unionSlots (normalized.drop center)
  let K := E ∩ (seed \ I)
  change IsFullSchedule prec m Finset.univ (normalized++[finalSlot]) at complete
  change seed=Finset.univ \ finalSlot at cover
  intro U marks last normalizedU uf ulen feas prefixEq sorted ending endSep markSep links
  let P := normalized.take center
  let S := P ++ U.reverse
  let refTime := fun q : ℕ => normalized.length+1-q
  let actual := center::marks.reverse.map refTime
  have lo := sep.2.1;have hi := sep.2.2.1
  have plen : P.length=center := by simp [P,hi]
  have len : normalized.length = center+U.length := by simp only [List.length_drop] at ulen;omega
  have slen : S.length=normalized.length := by simp [S,plen,len]
  have ht (q) (hq : q ∈ marks) := markSep q hq
  have forwardBounds {q} (hq : q ∈ marks) : center < refTime q ∧ refTime q ≤ S.length := by
    obtain ⟨qq,qu,_⟩ := ht q hq; dsimp [refTime];omega
  have order : actual.Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_map.mpr ?_⟩
    · intro t h;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h;exact (forwardBounds (List.mem_reverse.mp hq)).1
    · apply List.pairwise_reverse.mpr
      apply List.pairwise_iff_getElem.mpr
      intro i j il jl ij
      have h := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp sorted).2 i j il jl ij
      have bound := (ht _ (List.getElem_mem jl)).2.1
      dsimp [refTime];omega
  have domS : unionSlots S=seed := feas.2.2.1
  have domU : unionSlots U=E := uf.2.2.1
  have domOld : unionSlots normalized=seed := norm.1.2.2.1
  have sub : E ⊆ seed := by
    intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx;exact domOld ▸ (union_mem _ _).mpr ⟨B,(List.drop_sublist _ _).subset hB,xb⟩
  let τ (x : Fin N) := normalized.length+1-localTime S x
  let v := refTime center
  have onE {x} (hx : x ∈ E) : τ x = localTime U x := by
    obtain ⟨i,il,xi⟩ := location (domU ▸ hx)
    let j := U.length-1-i
    have jr : j<U.reverse.length := by simp [j];omega
    have rev : x ∈ U.reverse[j] := by simpa only [List.getElem_reverse,show U.length-1-j=i by dsimp [j];omega] using xi
    have js : P.length+j < S.length := by change _ < (P++U.reverse).length;simp only [List.length_append];omega
    have mem : x ∈ S[P.length+j] := by simpa [S,List.getElem_append_right] using rev
    have sTime := slot_time feas.2.1 js mem
    change localTime S x = P.length+j+1 at sTime
    dsimp only [τ];rw [sTime,slot_time uf.2.1 il xi];dsimp [j];omega
  have outside {x} (hx : x ∈ seed) (ne : x ∉ E) : localTime S x = localTime normalized x ∧ localTime S x ≤ center := by
    obtain ⟨i,il,xi⟩ := location (domOld ▸ hx)
    have ic : i<center := by
      by_contra! ci
      have j : i-center < (normalized.drop center).length := by simp;omega
      have h : x ∈ (normalized.drop center)[i-center] := by simpa only [List.getElem_drop,show center+(i-center)=i by omega] using xi
      exact ne ((union_mem _ _).mpr ⟨_,List.getElem_mem j,h⟩)
    have ip : i<P.length := by omega
    have is' : i<S.length := by omega
    have h : x ∈ S[i] := by simpa only [S,List.getElem_append_left ip,P,List.getElem_take] using xi
    rw [slot_time feas.2.1 is' h,slot_time norm.1.2.1 il xi];omega
  have span {x} (hx : x ∈ seed) : 1 ≤ localTime S x ∧ localTime S x ≤ normalized.length := by
    obtain ⟨i,il,h⟩ := location (domS ▸ hx);rw [slot_time feas.2.1 il h];omega
  have inRange {x} (hx : x ∈ seed) (h : τ x < v) : x ∈ E := by
    by_contra no;have := (outside hx no).2;dsimp [τ,v,refTime] at h;omega
  have timeDecrease {x y} (hx : x ∈ seed) (hy : y ∈ seed) (h : flip x y) : τ x < τ y := by
    have lt : localTime S y < localTime S x := schedule_inc feas hy hx h;have := span hx; dsimp [τ];omega
  have atomOld (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.atom a,ha,le_rfl,rfl⟩)
  have atomRev (a : Atom N) (ha : a.Valid m) : a.eval flip rr ∈ atom := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.atom a,ha,le_rfl,rfl⟩)
  have fsCard : finalSlot.card=m := by
    have j : S₀.length-1<S₀.length := by omega
    simpa only [finalSlot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j,Option.getD_some] using (h₀.1 _ (List.getElem_mem j)).1
  let centerSlot := normalized.getD (center-1) ∅
  have ci : center-1 < normalized.length := by omega
  have cmem : centerSlot=normalized[center-1] := by simp [centerSlot,List.getD_eq_getElem?_getD,ci]
  have ccard : centerSlot.card=m := cmem ▸ (norm.1.1 _ (List.getElem_mem ci)).1
  have newCenter {x} (hx : x ∈ centerSlot) : x ∈ seed ∧ τ x=v := by
    have ip : center-1<P.length := by omega
    have js : center-1<S.length := by omega
    have h : x ∈ S[center-1] := by simpa only [S,List.getElem_append_left ip,P,List.getElem_take,cmem] using hx
    have tm : localTime S x = center-1+1 := slot_time feas.2.1 js h
    refine ⟨domS ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem js,h⟩,?_⟩;dsimp [τ,v,refTime];omega
  let H := Finset.univ \ predCone prec finalSlot
  have hH : H ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.pred finalSlot) : Formula N).compl,fsCard,le_rfl,rfl⟩)
  have centerLate {x} (hx : x ∈ seed) (hh : x ∈ H) (h : v ≤ τ x) : x ∈ weakSuccCone flip centerSlot := by
    by_cases e : x ∈ E
    · have u := onE e;obtain ⟨j,hj,hx'⟩ := location (domU ▸ e);have jt := slot_time uf.2.1 hj hx'; dsimp [v,refTime] at h;omega
    · obtain ⟨eq,bound⟩ := outside hx e
      have nx : x ∉ I := fun l => (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp l).2
      rcases bound.lt_or_eq with lt|ec
      · exact Finset.mem_union_left _ (sep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domOld ▸ hx,nx⟩) (eq ▸ lt))
      · obtain ⟨i,il,xi⟩ := location (domOld ▸ hx); have tt := slot_time norm.1.2.1 il xi
        have ei : i=center-1 := by omega
        exact Finset.mem_union_right _ (by simpa only [cmem,ei] using xi)
  change slotsBetween S 0 center = slotsBetween normalized 0 center at prefixEq
  change IsFullSchedule prec m seed S at feas
  intro A gap different ne
  let row := fun r => U.getD (r-1) ∅
  let low (k : ℕ) := K.filter fun x => rr x ≤ k
  let sepAt (k t : ℕ) := if t=0 then low k=∅ else Separates flip U (low k) t
  let edge (p q : ℕ) := ∃ k ≤ N, (q=v → k=N) ∧ sepAt k p ∧
    (q<v → Separates flip U (low k) q) ∧ (q<v → ∃ e ∈ row q, ∀ y ∈ E \ low k, ¬flip y e)
  have veq : v=U.length+1 := by dsimp [v,refTime];omega
  have chain : (0::marks).IsChain edge := by
    apply List.isChain_iff_getElem.mpr
    intro i h
    let a := (0::marks)[i]'(by omega)
    let b := (0::marks)[i+1]'h
    have link := List.isChain_iff_getElem.mp links i h
    have bm : b ∈ marks := List.getElem_mem (by simpa using h)
    change edge a b
    obtain ⟨k,hk,pa,qb,spare⟩ := link
    have bounds := ht b bm;have nz : b≠0 := by omega
    change (if b=0 then low k=∅ else Separates flip U (low k) b) at qb
    rw [if_neg nz] at qb
    exact ⟨k,hk,by omega,pa,fun _ => qb,fun _ => spare⟩
  have lk : low N=K := by ext x;have := hr.1 x;simp [low,rr];omega
  have endEdge : edge last v := ⟨N,le_rfl,fun _ => rfl,by simpa only [sepAt,lk] using endSep,by simp,by simp⟩
  obtain ⟨p,q,pq,qv,⟨k,hk,terminal,psep,qsep,spare⟩,pleft,qright,eqGap⟩ := reversed_gap_boundary_indices S center normalized.length v lo (by dsimp [v,refTime];omega) slen marks last sorted (fun t ht' => ⟨(ht t ht').1,by have := (ht t ht').2.1;omega⟩) ending edge chain endEdge (by omega) A gap (by simpa only [prefixEq] using different)
  have lowEq {x} (hx : x ∈ E) : x ∈ low k ↔ x ∈ H ∧ rr x ≤ k := by have hw := sub hx;simp [low,K,I,H,hx,hw]
  have lowInSeed : low k ⊆ seed := fun _ hx => sub (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
  have same : A=slotsBetween U p q := by
    rw [eqGap];ext x;rw [between_mem (S := S) feas.2.1,between_mem uf.2.1,domU,domS]
    constructor
    · rintro ⟨hx,lo',hi'⟩
      have tspan := span hx
      have lhs : p < τ x ∧ τ x < q := by change normalized.length+1-q < localTime S x at lo';change localTime S x < normalized.length+1-p at hi';dsimp [τ];omega
      have ex := inRange hx (lhs.2.trans_le qv)
      exact ⟨ex,onE ex ▸ lhs⟩
    · rintro ⟨ex,lp,uq⟩;have et : normalized.length+1-localTime S x=localTime U x := onE ex
      have := span (sub ex)
      exact ⟨sub ex,by dsimp [refTime];omega,by dsimp [refTime];omega⟩
  obtain ⟨full,card,small⟩ := full_schedule_open_gap flip E U uf p q pq (qv.trans_eq veq)
  rw [← same] at full card small
  by_cases big : m<A.card
  case neg =>
    obtain ⟨sz,anti⟩ := small ne (by omega)
    exact Or.inl ⟨sz,fun x hx y hy => anti y hy x hx⟩
  have size : A.card < seed.card := by
    have cnt := full_count feas
    change seed.card=m*S.length at cnt
    have lt : q-1-p < S.length := by omega
    rw [card,cnt];exact Nat.mul_lt_mul_of_pos_left lt (by omega)
  have subset : A ⊆ E := by intro x hx;rw [same,between_mem uf.2.1,domU] at hx;exact hx.1
  let G := Finset.univ \ weakPredCone flip finalSlot
  let companion := succCone flip finalSlot
  let suffix := Atom.rankSuffixSet rr (k+1)
  let Q := (G ∩ suffix) ∪ companion
  have gEq : G = seed := by
    rw [cover];ext x;simp only [G,Finset.mem_sdiff,Finset.mem_univ,true_and,weakPredCone,Finset.mem_union];constructor
    · exact fun h hx => h (Or.inr hx)
    · intro notZ h;rcases h with bad|z
      · obtain ⟨y,hy,yx⟩ := (Finset.mem_filter.mp bad).2
        have sx : x∈seed := cover ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,notZ⟩
        obtain ⟨i,il,xi⟩ := location (s := normalized) (x := x) (domOld ▸ sx)
        have il' : i<(normalized++[finalSlot]).length := by simp;omega
        have fl : normalized.length<(normalized++[finalSlot]).length := by simp
        have hxy := complete.2.2.2 _ _ fl il' y x (by simpa using hy) (by simpa [List.getElem_append_left il] using xi) yx
        omega
      · exact notZ z
  have compSeed : companion ⊆ seed := by
    intro x h;rw [cover];obtain ⟨z,hz,pxz⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (complete.1 finalSlot (by simp)).2 _ h _ hz pxz⟩
  have qSeed : Q ⊆ seed := Finset.union_subset (Finset.inter_subset_left.trans gEq.subset) compSeed
  have qual {x} (ex : x∈E) : x∈Q ↔ x∉low k := by
    have sx := sub ex
    rw [lowEq ex];change x ∈ (G ∩ suffix) ∪ predCone prec finalSlot ↔ ¬(x ∈ Finset.univ \ predCone prec finalSlot ∧ rr x ≤ k)
    simp only [gEq,suffix,Atom.rankSuffixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,sx]
    by_cases hx : x∈predCone prec finalSlot <;> simp_all only [or_true,or_false,hx,true_and,not_true_eq_false,not_false_eq_true,false_and,true_iff,not_le] <;> omega
  have qeq : A ∩ Q = A \ low k := by ext x;simp only [Finset.mem_inter,Finset.mem_sdiff];exact and_congr_right (fun ax => qual (subset ax))
  have ur (r) (lo : 1≤r) (hi : r≤U.length) {x} (hx : x ∈ row r) : x∈E ∧ localTime U x=r := by
    have ri : r-1<U.length := by omega
    have hm : x∈U[r-1] := by simpa [row,List.getD_eq_getElem?_getD,ri] using hx
    exact ⟨domU ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ri,hm⟩,(slot_time uf.2.1 ri hm).trans (Nat.sub_add_cancel lo)⟩
  have rowAt {x r} (ex : x∈E) (et : localTime U x=r) : x ∈ row r := by
    obtain ⟨i,hi,xi⟩ := location (domU ▸ ex);have eq := slot_time uf.2.1 hi xi
    have ir : r-1=i := by omega
    simpa only [row,ir,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using xi
  have prange : p≤U.length := by omega
  have past (nz : p≠0) (x) (hx : x∈Q) (ex : x∈E) (when : localTime U x ≤ p) : x ∈ weakPredCone flip (row p) := by
    rcases when.lt_or_eq with lt|eq
    · exact Finset.mem_union_left _ ((show Separates flip U (low k) p by simpa [sepAt,nz] using psep).2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domU ▸ ex,(qual ex).mp hx⟩) lt)
    · exact Finset.mem_union_right _ (rowAt ex eq)
  let T (x : Fin N) := if x∈seed then τ x else 0
  have tmem {x} (hx : x ∈ seed) : T x=τ x := if_pos hx
  have tb {x} (hx : x∈seed) : 1≤T x ∧ T x<normalized.length+1 := by
    have := span hx;rw [tmem hx];dsimp [τ];omega
  have te {x} (hx : x∈E) : T x=localTime U x := (tmem (sub hx)).trans (onE hx)
  have inter (x) : x∈A ↔ p<T x ∧ T x<q := by
    rw [same,between_mem uf.2.1,domU];constructor
    · rintro ⟨ex,lo,hi⟩;rw [te ex];exact ⟨lo,hi⟩
    · rintro ⟨lo,hi⟩;have sx : x∈seed := by by_contra h;simp [T,h] at lo
      have ex := inRange sx ((tmem sx ▸ hi).trans_le qv)
      exact ⟨ex,te ex ▸ lo,te ex ▸ hi⟩
  have rinc {x y} (h : flip x y) : T x < T y := by
    by_cases sx : x∈seed <;> by_cases sy : y∈seed
    · exact (tmem sx ▸ tmem sy ▸ timeDecrease sx sy h)
    · have yz : y∈finalSlot := by by_contra no;apply sy;rw [cover];simp [no]
      obtain ⟨i,il,xi⟩ := location (domOld ▸ sx)
      have lt := complete.2.2.2 normalized.length i (by simp) (by simp;omega) y x (by simpa using yz) (by simpa [List.getElem_append_left il] using xi) h
      omega
    · rw [show T x=0 from if_neg sx];exact (tb sy).1
    · have z {u} (hu : u∉seed) : u∈finalSlot := by by_contra no;apply hu;rw [cover];simp [no]
      exact ((complete.1 _ (by simp)).2 y (z sy) x (z sx) h).elim
  let leftSlot := if p=0 then ∅ else row p
  let rightSlot := if q=v then centerSlot else row q
  have atomGroup (X : Finset (Fin N)) (hX : X∈F (m+4)) : grouped (m+4) 2 X :=
    ⟨X,Finset.mem_union_left _ hX,[],Or.inl le_rfl,by simp,rfl⟩
  have qcost : grouped (m+4) 2 Q := by
    let f : Formula N := .union (.inter (.compl (.atom (.boundary finalSlot))) (.compl (.atom (.rankSuffix (N+2-(k+1)))))) (.atom (.pred finalSlot))
    apply atomGroup;apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,f,⟨⟨fsCard,⟨by omega,by omega⟩⟩,fsCard⟩,show 3 ≤ m+4 by omega,?_⟩
    have suffixEq : suffix = Finset.univ \ Atom.rankSuffixSet rank (N+2-(k+1)) := by
      ext x;simp only [suffix,Atom.rankSuffixSet,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and];dsimp only [rr];have := hr.1 x;omega
    change ((Finset.univ \ finalSlot) ∩ (Finset.univ \ Atom.rankSuffixSet rank (N+2-(k+1)))) ∪ predCone prec finalSlot = (G ∩ suffix) ∪ companion
    rw [gEq,cover,suffixEq];rfl
  have atom1 (B : Finset (Fin N)) (ok : B=∅ ∨ B.card=m) :
      succCone flip B ∈ atom ∧ weakPredCone flip B ∈ atom := by
    rcases ok with rfl|h
    · have e := atomOld .empty trivial;simp [succCone,weakPredCone,predCone];exact e
    · exact ⟨atomRev (.succ B) h,atomRev (.weakPred B) h⟩
  have rcard (j) (hj : j≠0) (bound : j ≤ U.length) : (row j).card=m := by
    have ji : j-1 < U.length := by omega
    simpa [row,List.getD_eq_getElem?_getD,ji] using (uf.1 _ (List.getElem_mem ji)).1
  have lat := atom1 leftSlot (by by_cases h : p=0;exact Or.inl (if_pos h);right;simpa [leftSlot,h] using rcard p h prange)
  have rat : rightSlot.card=m := by by_cases eq : q=v;simpa [rightSlot,eq] using ccard;simpa [rightSlot,eq] using rcard q (by omega) (by omega)
  have ltime {x} (h : x ∈ leftSlot) : T x=p := by
    by_cases eq : p=0
    · simp [leftSlot,eq] at h
    · have hh := ur p (by omega) prange (show x∈row p by simpa [leftSlot,eq] using h);exact (te hh.1).trans hh.2
  have rtime {x} (h : x ∈ rightSlot) : T x=q := by
    by_cases eq : q=v
    · have hh := newCenter (show x∈centerSlot by simpa [rightSlot,eq] using h);exact (tmem hh.1).trans (hh.2.trans eq.symm)
    · have hh := ur q (by omega) (by omega) (show x∈row q by simpa [rightSlot,eq] using h);exact (te hh.1).trans hh.2
  let R := Finset.univ.filter fun x => rr x≤k
  let L := seed ∩ (H ∩ R)
  have llocal {x} (e : x∈E) : x ∈ L ↔ x ∈ low k := by simp only [L,R,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,sub e,lowEq e]
  have rightBefore {x} (xa : x ∈ A) (xh : x ∉ L) : x ∈ predCone flip rightSlot := by
    have ex := subset xa;have tx := (inter x).mp xa
    by_cases eq : q=v
    · have lowN : low k=K := terminal eq ▸ lk
      have notK : x∉K := lowN ▸ mt (llocal ex).mpr xh
      have ix : x∈I := by by_contra no;exact notK (Finset.mem_inter.mpr ⟨ex,Finset.mem_sdiff.mpr ⟨sub ex,no⟩⟩)
      have oldTime : center < localTime normalized x := by
        obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp ex
        obtain ⟨i,il,rfl⟩ := List.mem_iff_getElem.mp hB
        have si : center+i < normalized.length := by simp only [List.length_drop] at il;omega
        have h := slot_time norm.1.2.1 si (x := x) (by simpa only [List.getElem_drop] using xb)
        omega
      simpa only [rightSlot,if_pos eq,centerSlot,predCone,succCone,flip] using sep.2.2.2.2 x ix oldTime
    · have hs := qsep (lt_of_le_of_ne qv eq)
      simpa only [rightSlot,if_neg eq] using hs.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨domU ▸ ex,mt (llocal ex).mpr xh⟩) (te ex ▸ tx.2)
  have ra {x} (sx : x∈seed) (ex : x∈E) (xlow : x∈L) (qt : q ≤ T x) (xv : T x<v) : x∈weakSuccCone flip rightSlot := by
    have lt : q<v := qt.trans_lt xv
    rw [show rightSlot=row q from if_neg lt.ne]
    rcases qt.eq_or_lt with e|l
    · exact Finset.mem_union_right _ (rowAt ex ((te ex).symm.trans e.symm))
    · exact Finset.mem_union_left _ ((qsep lt).2.2.2.2 x ((llocal ex).mp xlow) (te ex ▸ l))
  have nodeA : node A := by
    refine ⟨T,0,p,q,normalized.length+1,L,by omega,pq,by omega,inter,Q,qcost,predCone flip rightSlot,atomRev (.pred _) rat,weakPredCone flip leftSlot,lat.2,?_,?_,?_,?_,?_,succCone flip leftSlot,lat.1,Finset.univ,atomOld .univ trivial,weakSuccCone flip rightSlot,atomRev (.weakSucc _) rat,?_,?_,?_,?_,Or.inr ?_⟩
    · intro x hx;rw [llocal (subset hx)];exact qual (subset hx)
    · intro x hx;exact rightBefore (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
    · intro x h;obtain ⟨z,hz,hp⟩ := (Finset.mem_filter.mp h).2;exact rtime hz ▸ rinc hp
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · obtain ⟨z,hz,hp⟩ := (Finset.mem_filter.mp h).2;exact ltime hz ▸ (rinc hp).le
      · exact (ltime h).le
    · intro x h when;have sx := qSeed h;have ex := inRange sx (show τ x < v from tmem sx ▸ when.trans_lt (pq.trans_le qv))
      by_cases zero : p=0
      · have := (tb sx).1;omega
      · simpa only [leftSlot,if_neg zero] using past zero x h ex (te ex ▸ when)
    · intro x hx;obtain ⟨xa,xl⟩ := Finset.mem_inter.mp hx;have ex := subset xa;have hlow := (llocal ex).mp xl
      apply Finset.mem_inter.mpr;refine ⟨?_,Finset.mem_univ _⟩
      by_cases zero : p=0
      · have empty : low k=∅ := by simpa [sepAt,zero] using psep
        simpa [empty] using hlow
      · have sp : Separates flip U (low k) p := by simpa [sepAt,zero] using psep
        simpa only [leftSlot,if_neg zero] using sp.2.2.2.2 x hlow (te ex ▸ ((inter x).mp xa).1)
    · intro x hx;obtain ⟨z,hz,hp⟩ := (Finset.mem_filter.mp hx).2;exact ltime hz ▸ rinc hp
    · intro x _;by_cases sx : x∈seed;exact (tb sx).2;simp [T,sx]
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · obtain ⟨z,hz,hp⟩ := (Finset.mem_filter.mp h).2;exact rtime hz ▸ (rinc hp).le
      · exact (rtime h).ge
    · refine ⟨companion,atomRev (.succ finalSlot) fsCard,R,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.rankSuffix (k+1)) : Formula N).compl,⟨by omega,by omega⟩,le_rfl,by ext; simp [Atom.eval,Atom.rankSuffixSet,Formula.eval,R,rr]⟩),weakSuccCone flip centerSlot,atomRev (.weakSucc centerSlot) ccard,v,qv,?_,?_,?_,?_⟩
      · intro x pos _;have sx : x∈seed := by by_contra no;simp [T,no] at pos
        simp [L,H,companion,succCone,predCone,flip,sx]
      · intro x hx;rcases Finset.mem_union.mp hx with d|z
        · obtain ⟨y,hy,pyx⟩ := (Finset.mem_filter.mp d).2;have ctime := (tmem (newCenter hy).1).trans (newCenter hy).2;exact ctime ▸ (rinc pyx).le
        · exact ((tmem (newCenter z).1).trans (newCenter z).2).ge
      · intro x hx h;obtain ⟨sx,hh⟩ := Finset.mem_inter.mp hx;exact centerLate sx (Finset.mem_inter.mp hh).1 (tmem sx ▸ h)
      · intro x xl qt xv;have sx := (Finset.mem_inter.mp xl).1; exact ra sx (inRange sx (tmem sx ▸ xv)) xl qt xv
  obtain ⟨D,ad,rest,split⟩ := descendants_of_switched_gap m prec hm hp rank hr S₀ h₀ walk several normalized left right center cover hsw hpast pri leftEq rightEq lr rR norm complete sep dual U marks last normalizedU uf ulen feas prefixEq sorted ending endSep markSep links A gap different big p q k pq (qv.trans_eq veq) hk (fun e => terminal (e.trans veq.symm)) psep (fun h => qsep (veq ▸ h)) (fun h => spare (veq ▸ h)) same full qeq qSeed past
  exact Or.inr ⟨big,size,D,ad,fun X hx => by by_cases e : X=A;exact e ▸ nodeA;exact rest X hx e,split⟩
