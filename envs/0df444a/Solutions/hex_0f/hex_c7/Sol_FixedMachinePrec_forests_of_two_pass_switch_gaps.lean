-- Prove2me | solution 1 for FixedMachinePrec.forests_of_two_pass_switch_gaps
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:26:40.607539+00:00
-- url     : https://prove2.me/submissions/5a467169-24d5-4879-ad01-1f2737256d7d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_15.hex_c7.Thm_FixedMachinePrec_two_pass_gap_origin
import Theorems.hex_b1.hex_6d.Thm_FixedMachinePrec_full_schedule_open_gap
import Theorems.hex_56.hex_92.Thm_FixedMachinePrec_second_switch_history_predicate
import Theorems.hex_f8.hex_98.Thm_FixedMachinePrec_descendants_after_same_frame_injection
import Theorems.hex_05.hex_cf.Thm_FixedMachinePrec_descendants_after_second_reversal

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


private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩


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
        let E₂ := unionSlots (V.drop v)
        let K₂ := E₂ \ rightCone
        ∀ (U₂ : List (Finset (Fin N))) (more : List ℕ) (last₂ : ℕ), IsFullSchedule prec m E₂ U₂ → U₂.length=V.length-v →
        (∃ X Y, X.toFinset=K₂ ∧ Y.toFinset=E₂ \ K₂ ∧ X.Pairwise (fun x y => rank x < rank y) ∧ Y.Pairwise (fun x y => rank x < rank y) ∧ IsPriorityList prec E₂ (X++Y) ∧ IsNormalized prec m E₂ (X++Y) U₂) →
        (0::more).Pairwise (· < ·) → (0::more).getLast?=some last₂ →
        let sep₂ := fun L z => if z=0 then L=∅ else Separates prec U₂ L z
        sep₂ K₂ last₂ → (0::more).IsChain (fun a b => ∃ k ≤ N, let L := K₂.filter fun x => rank x ≤ k
          sep₂ L a ∧ sep₂ L b ∧ ∃ e ∈ U₂.getD (b-1) ∅, ∀ y ∈ E₂ \ L, ¬prec y e) →
        (∀ j∈more, 1 ≤ j ∧ j ≤ U₂.length ∧ ∃ k ≤ N, Separates prec U₂ (K₂.filter fun x => rank x ≤ k) j) →
        let s := U₂ ++ (V.take v).reverse
        let ts := more ++ kept.reverse.map (fun z => V.length+1-z)
        IsFullSchedule prec m A s → ts≠[] → ts.Pairwise (· < ·) → (∀ j∈ts, 1 ≤ j ∧ j ≤ s.length) →
        (∀ z∈kept, V.length+1-z∈ts ∧ slotsBetween s 0 (V.length+1-z) = slotsBetween V.reverse 0 (V.length+1-z)) →
        (∀ j∈more, cut A s j) →
        ∀ X∈gaps s ts,  X.Nonempty → (X.card=m ∧ IsAntichainSet prec X) ∨
            (m < X.card ∧ X.card < A.card ∧ ∃ D : Finset (Finset (Fin N)), X∈D ∧ (∀ Y∈D,node Y) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)  )   := by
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
  let E₂ := unionSlots (V.drop v)
  let K₂ := E₂ \ rightCone
  intro U₂ more last₂ uf₂ len₂ norm₂ ord₂ end₂ ex₂ chain₂ marks₂
  let s := U₂ ++ (V.take v).reverse
  let ts := more ++ kept.reverse.map (fun z => V.length+1-z)
  intro fs tne ord bounds keep cert X gap ne
  have unionV : unionSlots V = A := norm.1.2.2.1
  have dom₂ : unionSlots U₂ = E₂ := uf₂.2.2.1
  have vmBound := centerSep.2.2.1
  have vp := centerSep.2.1
  have nlen : V.length=v+U₂.length := by omega
  have lrange (j) (hj : j ∈ more) : j ≤ U₂.length := (marks₂ j hj).2.1
  let R (i j : ℕ) := ∃ F, (∃ h, 1 ≤ h ∧ h ≤ N+1 ∧ (F=companion ∪ Atom.rankSuffixSet rr h ∨ F=companion ∩ Atom.rankSuffixSet rr h)) ∧
    (if i=0 then (A∩(P \ F))⊆ext else Separates flip V (A∩(P \ F)) i) ∧
    (if j=0 then (A∩(P \ F))⊆ext else Separates flip V (A∩(P \ F)) j) ∧
    ((∃ e∈V.getD (j-1) ∅, ∀ y∈A \ (A∩(P \ F)), ¬flip y e) ∨ i=0 ∧ j=v ∧ A∩(P \ F)=A∩P)
  let T (i j : ℕ) := ∃ u ≤ N, let L := K₂.filter (fun x => rank x≤u)
    (if i=0 then L=∅ else Separates prec U₂ L i) ∧ (if j=0 then L=∅ else Separates prec U₂ L j) ∧ ∃ e∈U₂.getD (j-1) ∅, ∀ y∈E₂ \ L, ¬prec y e
  have origin := two_pass_gap_origin V U₂ v vp vmBound len₂ kept more last₂ order ord₂ ending end₂ lrange R T chain chain₂ X gap
  have cnt := full_count fs;change A.card=m*s.length at cnt
  have lenS : s.length=V.length := by simp [s,show (V.take v).length=v by simp [vmBound],nlen,Nat.add_comm]
  rcases origin with ⟨l,r,lt,rv,⟨F,hF,ls,rs,spare'⟩,eq⟩ | ⟨l,r,lt,rmax,edge,eq⟩
  · obtain ⟨valid,hc,small⟩ := full_schedule_open_gap flip A V norm.1 l r lt (by omega)
    rw [←eq] at valid hc small
    by_cases big' : m<X.card
    case neg => obtain ⟨sz,anti⟩ := small ne (by omega);exact Or.inl ⟨sz,fun x hx y hy => anti y hy x hx⟩
    have less : X.card<A.card := by rw [cnt,hc];apply Nat.mul_lt_mul_of_pos_left _ (by omega);omega
    let L := A ∩ (P \ F)
    let boundSlot := if l=0 then leftSlot else V.getD (l-1) ∅
    let Inj := ext \ P
    have lowCone : X∩L ⊆ succCone flip boundSlot ∩ P := by
      intro x hx;obtain ⟨hx,hl⟩ := Finset.mem_inter.mp hx
      have xP := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hl).2).1
      refine Finset.mem_inter.mpr ⟨?_,xP⟩
      by_cases z : l=0
      · have hL : L ⊆ ext := by simpa only [if_pos z] using ls
        exact (show boundSlot=leftSlot from if_pos z) ▸ hL hl
      · have hs : Separates flip V L l := by simpa only [if_neg z] using ls
        rw [eq,between_mem norm.1.2.1] at hx;simpa only [boundSlot,if_neg z] using hs.2.2.2.2 x hl hx.2.1
    have highCone : X \ L ⊆ predCone flip (V.getD (r-1) ∅) := by
      intro x hx;obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp hx;rw [eq,between_mem norm.1.2.1] at hx
      have hs : Separates flip V L r := by simpa only [if_neg (show r≠0 by omega)] using rs
      exact hs.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨hx.1,no⟩) hx.2.2
    have labels : A ∩ (F ∪ Inj) = A \ L := by
      ext x;simp only [L,Inj,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff];by_cases ax : x∈A
      · have h (no : x∉P) : x∈ext := firstCovered (Finset.mem_sdiff.mpr ⟨ax,fun h => no (cover (Finset.mem_inter.mpr ⟨ax,h⟩))⟩)
        clear * - ax h;tauto
      · clear * - ax;tauto
    have trans : IsStrictOrder' flip := ⟨hp.1,fun x y z xy yz => hp.2 z y x yz xy⟩
    have upCone (Z : Finset (Fin N)) {x y} (h : x∈succCone flip Z) (p : flip x y) : y∈succCone flip Z := by
      obtain ⟨a,ha,ax⟩ := (Finset.mem_filter.mp h).2;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,trans.2 _ _ _ ax p⟩
    have increasing {x y} (h : flip x y) : rr x < rr y := by
      have lt := hr.2.2 y x h;have hx := hr.1 x;have hy := hr.1 y;dsimp [rr];clear * - lt hx hy;omega
    have upF {x y} (fx : x∈F) (xy : flip x y) : y∈F := by
      obtain ⟨h,_,_,e|e⟩ := hF
      · rw [e] at fx ⊢;rcases Finset.mem_union.mp fx with dx|rx
        · exact Finset.mem_union_left _ (upCone _ dx xy)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp rx).2.trans (increasing xy).le⟩)
      · rw [e] at fx ⊢;obtain ⟨dx,rx⟩ := Finset.mem_inter.mp fx
        exact Finset.mem_inter.mpr ⟨upCone _ dx xy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp rx).2.trans (increasing xy).le⟩⟩
    have up (x) (hx : x∈F∪Inj) (y) (xy : flip x y) : y∈F∪Inj := by
      rcases Finset.mem_union.mp hx with fx|inj;exact Finset.mem_union_left _ (upF fx xy)
      obtain ⟨desc,nop⟩ := Finset.mem_sdiff.mp inj;apply Finset.mem_union_right;apply Finset.mem_sdiff.mpr;refine ⟨upCone _ desc xy,?_⟩
      intro py;obtain ⟨z,hz,yz⟩ := (Finset.mem_filter.mp py).2;exact nop (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,trans.2 _ _ _ xy yz⟩)
    refine Or.inr ⟨big',less,?_⟩
    subst X
    exact descendants_after_same_frame_injection m prec hm hp rank hr seed finalSlot exterior history kind formula normalized center original complete sep dual U marks last Upri uf ulen whole pref ordOld endingOld ex marksOK links A agap different big p q k pq qb kb terminal psep qsep spare same full localQ globalQ past cover firstCovered birth a b d t V kept v hpri norm sorted ab bb db tb order ending vm centerSep atMarks chain U₂ more last₂ uf₂ len₂ norm₂ ord₂ end₂ ex₂ chain₂ marks₂ fs tne ord bounds keep cert l r lt rv F hF ls rs spare' big' valid lowCone highCone labels up
  · obtain ⟨valid,hc,small⟩ := full_schedule_open_gap prec E₂ U₂ uf₂ l r lt rmax
    rw [←eq] at valid hc small
    by_cases big' : m<X.card
    case neg => exact Or.inl (small ne (by omega))
    have less : X.card<A.card := by rw [cnt,hc];apply Nat.mul_lt_mul_of_pos_left _ (by omega);omega
    let low (k : ℕ) := K₂.filter fun x => rank x ≤ k
    let sep₂ := fun L j => if j=0 then L=∅ else Separates prec U₂ L j
    obtain ⟨k₂,hN,term,sl,sr,extra⟩ : ∃ k₂ ≤ N, (r=U₂.length+1 → k₂=N) ∧ sep₂ (low k₂) l ∧ (r<U₂.length+1 → Separates prec U₂ (low k₂) r) ∧ (r<U₂.length+1 → ∃ e ∈ U₂.getD (r-1) ∅, ∀ y ∈ E₂ \ low k₂, ¬prec y e) := by
      rcases edge with ⟨ub,k₂,hk,sa,sb,spare⟩ | ⟨el,er⟩
      · exact ⟨k₂,hk,by omega,sa,fun _ => (show Separates prec U₂ (low k₂) r by simpa only [if_neg (show r≠0 by omega)] using sb),fun _ => spare⟩
      · have lowN : low N=K₂ := by ext x;simp [low,(hr.1 x).2]
        exact ⟨N,le_rfl,fun _ => rfl,by simpa only [lowN,el,sep₂] using ex₂,by omega,by omega⟩
    let oldCenter := normalized.getD (center-1) ∅
    let newG := (((Finset.univ \ weakPredCone prec rightSlot) \ weakPredCone prec oldCenter) \ predCone prec finalSlot) ∩ Atom.rankSuffixSet rank (N+1-k)
    have eK : E \ predCone prec finalSlot = K := by
      have sub : E ⊆ seed := by intro x hx;obtain ⟨z,hz,xz⟩ := (union_mem _ _).mp hx;exact (show unionSlots normalized=seed from original.2.2.1) ▸ (union_mem _ _).mpr ⟨z,(List.drop_sublist _ _).subset hz,xz⟩
      ext x;simp only [K,I,Finset.mem_inter,Finset.mem_sdiff];have h := @sub x;clear * - h;tauto
    have useSep (hh : q<U.length+1) : Separates flip U ((unionSlots (normalized.drop center) \ predCone prec finalSlot).filter (fun x => N+1-rank x ≤ k)) q := by
      change Separates flip U ((E \ predCone prec finalSlot).filter (fun x => rr x ≤ k)) q;rw [eK];exact qsep hh
    obtain ⟨gcover,gpast,gup,cost⟩ := second_switch_history_predicate prec hp rank hr seed finalSlot exterior normalized complete original center sep U uf (by simpa using ulen) whole p q k pq qb kb terminal useSep
    change slotsBetween U p q \ succCone prec rightSlot ⊆ newG at gcover
    rw [← same] at gcover
    let entry := newG ∩ Atom.rankSuffixSet rank (k₂+1)
    let D₂ := succCone prec rightSlot
    have subE : E₂ ⊆ A := by
      intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx;exact unionV ▸ (union_mem _ _).mpr ⟨_,(List.drop_sublist _ _).subset hB,xb⟩
    have qualOn (x) (hx : x∈A) : x∈entry ∪ D₂ ↔ x∉((Finset.univ \ D₂) ∩ (Finset.univ.filter fun x => rank x≤k₂)) := by
      have yes (no : x∉D₂) := gcover (Finset.mem_sdiff.mpr ⟨hx,no⟩)
      simp only [entry,Atom.rankSuffixSet,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,Finset.mem_sdiff,true_and]
      by_cases d : x∈D₂ <;> simp [d] <;> first | exact fun _ => yes d | omega
    have labels : A∩(entry ∪ D₂) = A \ (A∩((Finset.univ \ D₂) ∩ (Finset.univ.filter fun x => rank x≤k₂))) := by
      ext x;simp only [Finset.mem_inter,Finset.mem_sdiff];by_cases ax : x∈A
      · have rel := qualOn x ax;simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and] at rel ⊢;clear * - rel ax;tauto
      · clear * - ax;tauto
    have labelsX : X∩(entry ∪ D₂) = X \ low k₂ := by
      ext x;simp only [Finset.mem_inter,Finset.mem_sdiff];apply and_congr_right;intro hx
      have xe : x∈E₂ := by rw [eq,between_mem uf₂.2.1,dom₂] at hx;exact hx.1
      have rel := qualOn x (subE xe);simpa only [low,K₂,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_univ,true_and,xe,D₂,companion,rightCone,P,predCone,succCone,flip] using rel
    subst X
    exact Or.inr ⟨big',less,descendants_after_second_reversal m prec hm hp rank hr seed finalSlot exterior history kind formula normalized center original complete sep dual U marks last Upri uf ulen whole pref ordOld endingOld ex marksOK links A agap different big p q k pq qb kb terminal psep qsep spare same full localQ globalQ past cover firstCovered birth a b d t V kept v hpri norm sorted ab bb db tb order ending vm centerSep atMarks chain U₂ more last₂ uf₂ len₂ norm₂ ord₂ end₂ ex₂ chain₂ marks₂ fs tne ord bounds keep cert l r k₂ lt rmax hN term sl sr extra big' valid gcover gpast gup (cost _ (by omega) (by omega)) labels labelsX⟩
