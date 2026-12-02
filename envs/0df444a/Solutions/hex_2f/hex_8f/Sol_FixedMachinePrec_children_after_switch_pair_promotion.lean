-- Prove2me | solution 1 for FixedMachinePrec.children_after_switch_pair_promotion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T08:57:40.504849+00:00
-- url     : https://prove2.me/submissions/3e16ad1a-427b-4766-a69f-a305bfb085ac
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_bc.hex_aa.Thm_FixedMachinePrec_combine_two_pass_marks
import Theorems.hex_0f.hex_c7.Thm_FixedMachinePrec_forests_of_two_pass_switch_gaps

open FixedMachinePrec

private def beforeSlot {N} (p : Fin N → Fin N → Prop) (a b : Finset (Fin N)) :=
  Disjoint a b ∧ ∀ x ∈ a, ∀ y ∈ b, ¬p y x

private theorem full_iff {N m} {p : Fin N → Fin N → Prop} {W S} : IsFullSchedule p m W S ↔
    (∀ a ∈ S, a.card = m ∧ IsAntichainSet p a) ∧ S.Pairwise (beforeSlot p) ∧ unionSlots S = W := by
  constructor
  · rintro ⟨hslots,hd,hu,ho⟩
    refine ⟨hslots,List.pairwise_iff_getElem.mpr ?_,hu⟩
    intro i j hi hj hij
    exact ⟨List.pairwise_iff_getElem.mp hd i j hi hj hij,fun x hx y hy hp => hij.asymm (ho j i hj hi y x hy hx hp)⟩
  · rintro ⟨hslots,hw,hu⟩
    refine ⟨hslots,hw.imp (fun h => h.1),hu,?_⟩
    intro i j hi hj x y hx hy hxy
    by_contra! rev
    rcases rev.eq_or_lt with e | e
    · subst j; exact (hslots _ (List.getElem_mem hi)).2 _ hx _ hy hxy
    · exact (List.pairwise_iff_getElem.mp hw j i hj hi e).2 y hy x hx hxy

private theorem union_mem {N} (S : List (Finset (Fin N))) (x) : x ∈ unionSlots S ↔ ∃ a ∈ S, x ∈ a := by
  unfold unionSlots; induction S with | nil => simp | cons a s ih => simp [ih]

private theorem reverse_full {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : IsFullSchedule (fun x y => p y x) m W S.reverse := by
  obtain ⟨slots,order,cover⟩ := full_iff.mp hs
  apply full_iff.mpr
  refine ⟨?_,List.pairwise_reverse.mpr (order.imp ?_),?_⟩
  · intro A hA; obtain ⟨card,anti⟩ := slots A (List.mem_reverse.mp hA);exact ⟨card,fun x hx y hy => anti y hy x hx⟩
  · intro a b h;exact ⟨h.1.symm,fun x hx y hy => h.2 y hy x hx⟩
  · rw [← cover];ext x;simp only [union_mem,List.mem_reverse]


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


set_option maxHeartbeats 2000000 in
theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank) (seed : Finset (Fin N)) (finalSlot : Finset (Fin N)) (exterior : List (Finset (Fin N))) (history : Finset (Fin N))
    (kind : history=Finset.univ ∨ ∃ Z ∈ exterior, history=predCone prec Z)
    (formula : seed = predCone prec finalSlot ∪ (history \ weakSuccCone prec finalSlot)) (normalized : List (Finset (Fin N))) (center : ℕ)
    (original : IsFullSchedule prec m seed normalized) (complete : IsFullSchedule prec m Finset.univ (normalized ++ finalSlot :: exterior)) :
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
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
      ∀ A ∈ gaps S actual, A ≠ slotsBetween normalized 0 center → m < A.card →
      ∀ p q k : ℕ, p < q → q ≤ U.length+1 → k ≤ N →
      (q=U.length+1 → k=N) →
      let L := K.filter (fun x => rr x ≤ k)
      sep' L p → (q < U.length+1 → Separates flip U L q) →
      (q < U.length+1 → ∃ e ∈ U.getD (q-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      A = slotsBetween U p q → IsFullSchedule flip m A ((U.drop p).take (q-1-p)) →
      let G := history \ weakPredCone flip finalSlot
      let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
      let companion := succCone flip finalSlot
      (A ∩ (firstEntry ∪ companion) = A \ L) →
      (∀ x ∈ firstEntry ∪ companion, x ∈ seed) →
      (p ≠ 0 → ∀ x ∈ firstEntry ∪ companion, x ∈ E → localTime U x ≤ p → x ∈ weakPredCone flip (U.getD (p-1) ∅)) →
      let row := fun t => U.getD (t-1) ∅
      let leftSlot := if p=0 then finalSlot else row p
      let rightSlot := if q=U.length+1 then normalized.getD (center-1) ∅ else row q
      let rightCone := predCone flip rightSlot
      let leftCone := succCone flip leftSlot
      let Q := firstEntry ∪ companion
      (A ∩ Q ⊆ rightCone) → (A \ Q ⊆ leftCone) → (A \ companion ⊆ G) →
      ∀ (a b d t : List (Fin N)) (V : List (Finset (Fin N))) (kept : List ℕ) (v : ℕ),
        let pri := a++b++d++t
        IsPriorityList flip A pri → IsNormalized flip m A pri V →
        (∀ l ∈ [a,b,d,t], l.Pairwise (fun x y => rr x < rr y)) →
        a.toFinset=(A∩rightCone) \ Q → b.toFinset=(A∩Q) \ companion → d.toFinset=A∩companion → t.toFinset=A \ rightCone →
        (0::kept).Pairwise (· < ·) → (0::kept).getLast?=some v → v∈kept → Separates flip V (A∩rightCone) v →
        let flat := fun F => ∃ h, 1 ≤ h ∧ h ≤ N+1 ∧ (F=companion ∪ Atom.rankSuffixSet rr h ∨ F=companion ∩ Atom.rankSuffixSet rr h)
        let separates := fun F j => if j=0 then (A ∩ (rightCone \ F)) ⊆ leftCone else Separates flip V (A∩(rightCone \ F)) j
        (∀ j∈kept, 1 ≤ j ∧ j ≤ V.length ∧ ∃ F, flat F ∧ Separates flip V (A∩(rightCone \ F)) j) →
        (0::kept).IsChain (fun a b => ∃ F, flat F ∧ separates F a ∧ separates F b ∧
          ((∃ e ∈ V.getD (b-1) ∅, ∀ y ∈ A \ (A ∩ (rightCone \ F)), ¬flip y e) ∨ (a=0 ∧ b=v ∧ A∩(rightCone \ F)=A∩rightCone))) →
        ∃ (s : List (Finset (Fin N))) (ts : List ℕ), IsFullSchedule prec m A s ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ j∈ts, 1 ≤ j ∧ j ≤ s.length) ∧
          (∀ z∈kept, V.length+1-z∈ts ∧ slotsBetween s 0 (V.length+1-z) = slotsBetween V.reverse 0 (V.length+1-z)) ∧
          (∀ j∈ts, (∀ z∈kept, j ≠ V.length+1-z) → cut A s j) ∧
          ∀ X∈gaps s ts, X.Nonempty → (X.card=m ∧ IsAntichainSet prec X) ∨
            (m < X.card ∧ X.card < A.card ∧ ∃ D : Finset (Finset (Fin N)), X∈D ∧ (∀ Y∈D,node Y) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)  )  := by
  classical
  let I := seed ∩ predCone prec finalSlot
  let flip := fun x y => prec y x
  dsimp only;intro sep dual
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
  intro U marks last Upri uf ulen whole pref ordOld endingOld ex marksOK links
  intro A agap different big p q k pq qb kb terminal psep qsep spare same full
  let G := history \ weakPredCone flip finalSlot
  let companion := succCone flip finalSlot
  let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
  let Q := firstEntry ∪ companion
  let L := K.filter (fun x => rr x ≤ k)
  intro localQ globalQ past
  let row := fun t => U.getD (t-1) ∅
  let leftSlot := if p=0 then finalSlot else row p
  let rightSlot := if q=U.length+1 then normalized.getD (center-1) ∅ else row q
  let P := predCone flip rightSlot
  let D := companion
  let ext := succCone flip leftSlot
  have lowL : A ∩ Q = A \ L := localQ
  let rightCone := P
  let leftCone := ext
  intro cover firstCovered birth a b d t V kept v hpri norm sorted ab bb db tb order ending vm centerSep atMarks chain
  have flipStrict : IsStrictOrder' flip := ⟨hp.1,fun x y z hxy hyz => hp.2 z y x hyz hxy⟩
  have revRank : IsTopoRank flip rr := by
    refine ⟨fun x => ?_,?_,?_⟩
    · have := hr.1 x;dsimp [rr];omega
    · intro x y e;apply hr.2.1;change N+1-rank x=N+1-rank y at e;have := hr.1 x;have := hr.1 y;omega
    · intro x y h;have := hr.2.2 y x h;have := hr.1 x;have := hr.1 y;dsimp [rr];omega
  obtain ⟨S₂,more,last₂,full₂,len₂,ord₂,inc₂,ending₂,lastSep,links₂,fs,nonempty,ord,bounds,keep,newCuts,late,centerTime⟩ := combine_two_pass_marks hm flip flipStrict rr revRank A rightCone V norm.1 kept v order ending vm centerSep
  let s := S₂++(V.take v).reverse
  let ts := more++kept.reverse.map (fun z => V.length+1-z)
  let E₂ := unionSlots (V.drop v)
  let K₂ := E₂ \ rightCone
  have rankInvolution : (fun x : Fin N => N+1-rr x)=rank := by funext x;dsimp [rr];have := hr.1 x;omega
  rw [rankInvolution] at ord₂ links₂ newCuts
  have dom : unionSlots s=A := fs.2.2.1
  have dom₂ : unionSlots S₂=E₂ := full₂.2.2.1
  have sub₂ : E₂ ⊆ A := by
    intro x hx;obtain ⟨Z,hZ,xz⟩ := (union_mem _ _).mp hx;exact (show unionSlots V=A from norm.1.2.2.1) ▸ (union_mem _ _).mpr ⟨_,(List.drop_sublist _ _).subset hZ,xz⟩
  have rcard : rightSlot.card=m := by
    by_cases eq : q=U.length+1
    · have i : center-1<normalized.length := by have := sep.2.1;have := sep.2.2.1;omega
      simpa [rightSlot,eq,List.getD_eq_getElem?_getD,i] using (original.1 _ (List.getElem_mem i)).1
    · have i : q-1<U.length := by omega
      simpa [rightSlot,eq,row,List.getD_eq_getElem?_getD,i] using (uf.1 _ (List.getElem_mem i)).1
  have atomic (a : Atom N) (h : a.Valid m) : a.eval prec rank ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom a,h,le_rfl,rfl⟩)
  let H₀ := Finset.univ \ rightCone
  have hH : H₀ ∈ atom := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.pred rightSlot) : Formula N).compl,rcard,le_rfl,rfl⟩)
  let centerZ := V.getD (v-1) ∅
  have vc : v-1 < V.length := by have := centerSep.2.1;have := centerSep.2.2.1;omega
  have centerCard : centerZ.card=m := by simpa [centerZ,List.getD_eq_getElem?_getD,vc] using (norm.1.1 _ (List.getElem_mem vc)).1
  have cert (j) (hj : j∈more) : cut A s j := by
    obtain ⟨lo,hi,k,hk,localSep,early,later⟩ := newCuts j hj
    let Z := S₂.getD (j-1) ∅
    have ji : j-1 < S₂.length := by omega
    have zEq : Z=S₂[j-1] := by simp [Z,List.getD_eq_getElem?_getD,ji]
    have sz : Z.card=m := zEq ▸ (full₂.1 _ (List.getElem_mem ji)).1
    have ztime {x} (hx : x∈Z) : x∈A ∧ localTime s x=j := by
      have mem : x∈S₂[j-1] := zEq ▸ hx
      have il : j-1<s.length := by simp [s];omega
      have xs : x∈s[j-1] := by simpa only [s,List.getElem_append_left ji] using mem
      exact ⟨sub₂ (dom₂ ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ji,mem⟩),(slot_time fs.2.1 il xs).trans (Nat.sub_add_cancel lo)⟩
    have iffZ {x} (hx : x∈A) : x∈Z ↔ localTime s x=j := by
      constructor; exact fun h => (ztime h).2
      intro ht;obtain ⟨i,il,xi⟩ := location (s := s) (dom ▸ hx);have e : localTime s x=i+1 := slot_time fs.2.1 il xi
      have eq : i=j-1 := by clear * - ht e lo;omega
      simpa only [eq,s,List.getElem_append_left ji,zEq] using xi
    let R := Finset.univ.filter fun x => rank x ≤ k
    have lit : R ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.rankSuffix (k+1)) : Formula N).compl,⟨by omega,by omega⟩,le_rfl,by ext; simp [Formula.eval,Atom.eval,Atom.rankSuffixSet,R]⟩)
    refine ⟨localTime s,j,Or.inl (fun x => by rw [prefix_time fs.2.1,dom]),predCone prec Z,atomic (.pred Z) sz,succCone prec Z,atomic (.succ Z) sz,weakPredCone prec Z,atomic (.weakPred Z) sz,weakSuccCone prec Z,atomic (.weakSucc Z) sz,?_,?_,?_,?_,Or.inr ⟨H₀,hH,R,lit,weakSuccCone prec centerZ,atomic (.weakSucc centerZ) centerCard,V.length+1-v,?_,?_,?_,?_,?_⟩⟩
    · intro x hx h;obtain ⟨y,hy,xy⟩ := (Finset.mem_filter.mp h).2;exact (ztime hy).2 ▸ schedule_inc fs hx (ztime hy).1 xy
    · intro x hx h;obtain ⟨y,hy,yx⟩ := (Finset.mem_filter.mp h).2;exact (ztime hy).2 ▸ schedule_inc fs (ztime hy).1 hx yx
    · intro x hx;simp only [weakPredCone,Finset.mem_union,iffZ hx]
    · intro x hx;simp only [weakSuccCone,Finset.mem_union,iffZ hx]
    · have := centerSep.2.2.1;omega
    · intro x hx h;exact centerTime x h hx
    · intro x hx h hh;exact late x hx h (Finset.mem_sdiff.mp hh).2
    · exact early
    · exact later
  have sepMarks (j) (hj : j∈more) := (newCuts j hj).1
  have locals (j) (hj : j∈more) : 1 ≤ j ∧ j ≤ S₂.length ∧ ∃ k ≤ N, Separates prec S₂ (K₂.filter fun x => rank x ≤ k) j := by
    obtain ⟨lb,ub,k,hk,hsep,_,_⟩ := newCuts j hj;exact ⟨lb,ub,k,hk,hsep⟩
  refine ⟨s,ts,fs,nonempty,ord,bounds,keep,?_,?_⟩
  · intro j hj notKept
    rcases List.mem_append.mp hj with new|old
    · exact cert j new
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp old;exact False.elim (notKept z (List.mem_reverse.mp hz) rfl)
  · exact forests_of_two_pass_switch_gaps m prec hm hp rank hr seed finalSlot exterior history kind formula normalized center original complete sep dual U marks last Upri uf ulen whole pref ordOld endingOld ex marksOK links A agap different big p q k pq qb kb terminal psep qsep spare same full localQ globalQ past cover firstCovered birth a b d t V kept v hpri norm sorted ab bb db tb order ending vm centerSep atMarks chain S₂ more last₂ full₂ len₂ ord₂ inc₂ ending₂ lastSep links₂ locals fs nonempty ord bounds keep cert
