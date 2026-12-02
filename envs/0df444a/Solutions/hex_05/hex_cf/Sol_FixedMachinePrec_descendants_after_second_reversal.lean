-- Prove2me | solution 1 for FixedMachinePrec.descendants_after_second_reversal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T10:03:34.774296+00:00
-- url     : https://prove2.me/submissions/7bb2dad1-2e07-47e7-be0e-0634675faff5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_75.hex_4c.Thm_FixedMachinePrec_expand_pruned_switch_with_exchange_invariant
import Theorems.hex_29.hex_4e.Thm_FixedMachinePrec_flat_carries_along_refinements
import Theorems.hex_ee.hex_4f.Thm_FixedMachinePrec_reversed_interval_complete_witness
import Theorems.hex_70.hex_36.Thm_FixedMachinePrec_pruned_switch_boundary_exchange
import Theorems.hex_a0.hex_58.Thm_FixedMachinePrec_replace_middle_block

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



set_option maxHeartbeats 6500000 in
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
        ∀ a₂ b₂ k₂ : ℕ, a₂<b₂ → b₂≤U₂.length+1 → k₂≤N → (b₂=U₂.length+1 → k₂=N) →
        let low₂ := K₂.filter (fun x => rank x ≤ k₂)
        sep₂ low₂ a₂ → (b₂<U₂.length+1 → Separates prec U₂ low₂ b₂) →
        (b₂<U₂.length+1 → ∃ e∈U₂.getD (b₂-1) ∅, ∀ y∈E₂ \ low₂, ¬prec y e) →
        let X := slotsBetween U₂ a₂ b₂
        let oldCenter := normalized.getD (center-1) ∅
        let switched := (((Finset.univ \ weakPredCone prec rightSlot) \ weakPredCone prec oldCenter) \ predCone prec finalSlot) ∩ Atom.rankSuffixSet rank (N+1-k)
        let first := switched ∩ Atom.rankSuffixSet rank (k₂+1)
        let second := succCone prec rightSlot
        m < X.card → IsFullSchedule prec m X ((U₂.drop a₂).take (b₂-1-a₂)) →
        (A \ second ⊆ switched) → (∀ x∈switched, normalized.length+1-q < localTime (S++finalSlot::exterior) x) →
        (∀ x∈switched, ∀ y, prec x y → y∈switched) → first ∈ F 4 →
        (A∩(first ∪ second) = A \ (A ∩ ((Finset.univ \ second) ∩ (Finset.univ.filter fun x => rank x ≤ k₂)))) →
        (X∩(first ∪ second) = X \ low₂) →
        ∃ D : Finset (Finset (Fin N)), X∈D ∧(∀ Y∈D,node Y) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)    := by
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
  intro fs tne ord bounds keep cert a₂ b₂ k₂ ab₂ ub₂ hk₂ terminal₂ sa₂ sb₂ spare₂
  let X := slotsBetween U₂ a₂ b₂
  let low₂ := K₂.filter fun x => rank x ≤ k₂
  let oldCenter := normalized.getD (center-1) ∅
  let newG := (((Finset.univ \ weakPredCone prec rightSlot) \ weakPredCone prec oldCenter) \ predCone prec finalSlot) ∩ Atom.rankSuffixSet rank (N+1-k)
  let first := newG ∩ Atom.rankSuffixSet rank (k₂+1)
  let second := succCone prec rightSlot
  intro bigX valid gcover gpast gup cost labels labelsX
  let F₀ := normalized.take center
  let front := F₀ ++ (U.drop (q-1)).reverse
  let back := (U.take p).reverse ++ finalSlot::exterior
  let fullWitness := front++s++back
  let τ := localTime fullWitness
  let lo := normalized.length+1-q
  let hi := normalized.length+1-p
  have centerPos := sep.2.1;have centerBound := sep.2.2.1
  have flen : F₀.length=center := by simp [F₀,centerBound]
  have parentLen : normalized.length=center+U.length := by simp only [List.length_drop] at ulen;omega
  have equiv : IsFullSchedule prec m Finset.univ (F₀++U.reverse++finalSlot::exterior) := by
    simpa only [List.nil_append] using replace_middle_block m prec Finset.univ seed [] normalized (finalSlot::exterior) (F₀++U.reverse) (by simpa only [List.nil_append] using complete) original.2.2.1 whole
  obtain ⟨feasible,fl,bl,inside,localτ,unchanged,lastSlot,firstSlot⟩ := reversed_interval_complete_witness prec (by omega : 0 < m) F₀ U (finalSlot::exterior) equiv p q pq qb A full s fs
  change IsFullSchedule prec m Finset.univ fullWitness at feasible
  change front.length=F₀.length+U.length+1-q at fl
  change front.length+s.length+1=F₀.length+U.length+1-p at bl
  rw [flen,←parentLen] at fl bl
  change front.length=lo at fl;change front.length+s.length+1=hi at bl
  change front.getLast? = (if q=U.length+1 then F₀.getLast? else U[q-1]?) at lastSlot
  change back.head? = (if p=0 then (finalSlot::exterior).head? else U[p-1]?) at firstSlot
  change ∀ x, x∈A ↔ front.length < τ x ∧ τ x < front.length+s.length+1 at inside
  change ∀ x∈A, τ x=front.length+localTime s x at localτ
  change IsFullSchedule prec m A s at fs
  have unionV : unionSlots V=A := norm.1.2.2.1
  have timeA (x) : x∈A ↔ lo<τ x ∧ τ x<hi := by simpa only [←fl,←bl] using inside x
  have localA {x} (hx : x∈A) : τ x=lo+localTime s x := by simpa only [←fl] using localτ x hx
  have dom : unionSlots s=A := fs.2.2.1
  have d₂ : unionSlots U₂=E₂ := uf₂.2.2.1
  have dV : unionSlots V=A := norm.1.2.2.1
  have vl := centerSep.2.2.1;have vp := centerSep.2.1
  have nlen : V.length=v+U₂.length := by omega
  have slen : s.length=V.length := by simp [s,vl,nlen,Nat.add_comm]
  have part {x} (hx : x∈E₂) : x∈A ∧ localTime s x=localTime U₂ x := by
    obtain ⟨i,il,xi⟩ := location (d₂ ▸ hx)
    have js : i<s.length := by omega
    have h : x∈s[i] := by simpa only [s,List.getElem_append_left il] using xi
    exact ⟨dom ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem js,h⟩,(slot_time fs.2.1 js h).trans (slot_time uf₂.2.1 il xi).symm⟩
  have memE {x} (ax : x∈A) (early : localTime s x ≤ U₂.length) : x∈E₂ := by
    obtain ⟨i,il,xi⟩ := location (dom ▸ ax);have time := slot_time fs.2.1 il xi;have ii : i<U₂.length := by omega
    exact d₂ ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ii,by simpa only [s,List.getElem_append_left ii] using xi⟩
  have xspan (x) : x∈X ↔ lo+a₂ < τ x ∧ τ x < lo+b₂ := by
    simp only [X,between_mem uf₂.2.1,d₂];constructor
    · rintro ⟨xe,low,high⟩;have := localA (part xe).1;have := (part xe).2;omega
    · rintro ⟨low,high⟩;have ax := (timeA x).mpr ⟨by omega,by omega⟩
      have := localA ax;have xe := memE ax (by omega);have := (part xe).2;exact ⟨xe,by omega,by omega⟩
  have xl {x} (hx : x∈X) : x∈E₂ := by rw [show X=slotsBetween U₂ a₂ b₂ from rfl,between_mem uf₂.2.1,d₂] at hx;exact hx.1
  have zcard (j) (pos : 1 ≤ j) (bound : j ≤ U₂.length) : (U₂.getD (j-1) ∅).card=m := by
    have i : j-1<U₂.length := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some] using (uf₂.1 _ (List.getElem_mem i)).1
  have slot₂ {j x} (pos : 1≤j) (bound : j ≤ U₂.length) (hx : x∈U₂.getD (j-1) ∅) : x∈E₂ ∧ localTime U₂ x=j := by
    have i : j-1<U₂.length := by omega
    have mem : x∈U₂[j-1] := by simpa [List.getD_eq_getElem?_getD,i] using hx
    exact ⟨d₂ ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem i,mem⟩,(slot_time uf₂.2.1 i mem).trans (Nat.sub_add_cancel pos)⟩
  have z₂ {j x} (pos : 1≤j) (bound : j ≤ U₂.length) (hx : x∈U₂.getD (j-1) ∅) : τ x=lo+j := by
    obtain ⟨xe,e⟩ := slot₂ pos bound hx;rw [localA (part xe).1,(part xe).2,e]
  have rowAt {j x} (xe : x∈E₂) (e : localTime U₂ x=j) : x∈U₂.getD (j-1) ∅ := by
    obtain ⟨i,il,xi⟩ := location (d₂ ▸ xe);have tt := slot_time uf₂.2.1 il xi;have ji : j-1=i := by omega
    simpa only [List.getD_eq_getElem?_getD,ji,List.getElem?_eq_getElem il,Option.getD_some] using xi
  have ls : front.getLast?=some rightSlot := by
    by_cases e : q=U.length+1
    · have ci : center-1 < center := by omega
      have cn : center-1 < normalized.length := by omega
      rw [lastSlot,if_pos e];simp [F₀,rightSlot,e,List.getLast?_eq_getElem?,centerBound,List.getElem?_take,ci,cn,List.getD_eq_getElem?_getD]
    · have qi : q-1<U.length := by omega
      rw [lastSlot,if_neg e];simp [rightSlot,e,row,List.getD_eq_getElem?_getD,qi]
  have rs : back.head?=some leftSlot := by
    by_cases e : p=0
    · rw [firstSlot,if_pos e];simp [leftSlot,e]
    · have pi : p-1<U.length := by omega
      rw [firstSlot,if_neg e];simp [leftSlot,e,row,List.getD_eq_getElem?_getD,pi]
  have leftTime {x} (hx : x∈rightSlot) : τ x=lo := by
    have pos : 0<front.length := by dsimp only [lo] at fl;omega
    have ix : front.length-1<front.length := by omega
    have ez : front[front.length-1]=rightSlot := by simpa [List.getLast?_eq_getElem?,ix] using ls
    have il : front.length-1 < (front++s).length := by simp;omega
    have ij : front.length-1<fullWitness.length := by simp [fullWitness];omega
    have xi : x∈fullWitness[front.length-1] := by simpa only [fullWitness,List.getElem_append_left ij,List.getElem_append_left il,List.getElem_append_left ix,ez] using hx
    exact (slot_time feasible.2.1 ij xi).trans (by omega)
  have rightTime {x} (hx : x∈leftSlot) : τ x=hi := by
    have ne : back≠[] := by intro e;rw [e] at rs;contradiction
    have z : 0<back.length := List.length_pos_iff.mpr ne
    have rt : back[0]=leftSlot := by simpa [List.head?_eq_getElem?,z] using rs
    have il : (front++s).length<fullWitness.length := by simp [fullWitness,z]
    have xi : x∈fullWitness[(front++s).length] := by simpa only [fullWitness,List.getElem_append_right le_rfl,Nat.sub_self,rt] using hx
    exact (slot_time feasible.2.1 il xi).trans (by simp only [List.length_append];omega)
  have inc {x y} (h : prec x y) : τ x < τ y := schedule_inc feasible (Finset.mem_univ _) (Finset.mem_univ _) h
  have Qseed {x} (h : x∈first ∪ second) : lo<τ x := by
    rcases Finset.mem_union.mp h with f|d
    · have g := (Finset.mem_inter.mp f).1
      by_cases ax : x∈A
      · exact ((timeA x).mp ax).1
      · have eq := unchanged x ax;change τ x = localTime ((F₀++U.reverse)++finalSlot::exterior) x at eq
        exact eq ▸ gpast x g
    · obtain ⟨z,hz,hzx⟩ := (Finset.mem_filter.mp d).2;exact leftTime hz ▸ inc hzx
  let xLeft := if a₂=0 then rightSlot else U₂.getD (a₂-1) ∅
  let xRight := if b₂=U₂.length+1 then V.getD (v-1) ∅ else U₂.getD (b₂-1) ∅
  let entries := [first,second].filter (fun g => decide (g∩X).Nonempty)
  let qualifies (x : Fin N) := ∃ g∈entries,x∈g
  have qsub {x} (qx : qualifies x) : x∈first ∪ second := by
    obtain ⟨g,hg,hx⟩ := qx;rcases List.mem_cons.mp (List.mem_filter.mp hg).1 with rfl|h
    · exact Finset.mem_union_left _ hx
    · obtain rfl := List.mem_singleton.mp h;exact Finset.mem_union_right _ hx
  have onX (x) (hx : x∈X) : qualifies x ↔ x∉low₂ := by
    constructor
    · intro e;exact (Finset.mem_sdiff.mp (labelsX ▸ Finset.mem_inter.mpr ⟨hx,qsub e⟩)).2
    · intro h;obtain hq := (Finset.mem_inter.mp (labelsX ▸ Finset.mem_sdiff.mpr ⟨hx,h⟩)).2
      rcases Finset.mem_union.mp hq with f|d
      · exact ⟨first,List.mem_filter.mpr ⟨by simp,decide_eq_true ⟨x,Finset.mem_inter.mpr ⟨f,hx⟩⟩⟩,f⟩
      · exact ⟨second,List.mem_filter.mpr ⟨by simp,decide_eq_true ⟨x,Finset.mem_inter.mpr ⟨d,hx⟩⟩⟩,d⟩
  have e2mem {x} (xe : x∈E₂) : x∈low₂ ↔ x∈((Finset.univ \ second) ∩ (Finset.univ.filter fun x => rank x ≤ k₂)) := by
    simp only [low₂,K₂,E₂,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_inter];change (_ ∧ _) ∧ _ ↔ _;have xe' : x∈unionSlots (V.drop v) := xe
    simp only [xe',true_and];rfl
  have notlow {x} (xe : x∈E₂) (qx : x∈first∪second) : x∉low₂ := by intro h;exact (Finset.mem_sdiff.mp (labels ▸ Finset.mem_inter.mpr ⟨(part xe).1,qx⟩)).2 (Finset.mem_inter.mpr ⟨(part xe).1,(e2mem xe).mp h⟩)
  have pastQ (x) (qx : x∈first∪second) (hx : τ x ≤ lo+a₂) : x∈weakPredCone prec xLeft := by
    have l := Qseed qx; have ax := (timeA x).mpr ⟨l,by omega⟩
    have et := localA ax;have xe := memE ax (by omega);have e := (part xe).2
    have pos : a₂≠0 := by omega
    rw [show xLeft=U₂.getD (a₂-1) ∅ from if_neg pos]
    rcases (show localTime U₂ x ≤ a₂ by omega).lt_or_eq with lt|eq
    · have ls : Separates prec U₂ low₂ a₂ := by simpa only [if_neg pos] using sa₂
      exact Finset.mem_union_left _ (ls.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨d₂ ▸ xe,notlow xe qx⟩) lt)
    · exact Finset.mem_union_right _ (rowAt xe eq)
  have exteriorNo (z : a₂=0) (y) (hy : y∈xLeft) : ¬qualifies y := by
    have r : y∈rightSlot := by simpa [xLeft,z] using hy
    intro q;exact (Qseed (qsub q)).ne (leftTime r).symm
  obtain ⟨A₁,B₁,set₁,set₂,sort₁,sort₂,order₂,normalized₂⟩ := norm₂
  have set1 : A₁.toFinset=E₂ \ second := set₁
  have set2 : B₁.toFinset=E₂ ∩ second := by
    change B₁.toFinset=E₂ \ (E₂ \ second) at set₂
    rw [set₂];ext x;simp only [Finset.mem_sdiff,Finset.mem_inter];clear * -;tauto
  have forbidden := pruned_switch_boundary_exchange prec rank E₂ X first second (fun _ hx => xl hx) A₁ B₁ set1 set2 sort₁ sort₂ order₂ U₂ normalized₂
  have exchange (nz : a₂≠0) := forbidden a₂ (by omega) (by omega)
  let Z := V.getD (v-1) ∅
  let w := lo+U₂.length+1
  have vi : v-1<V.length := by omega
  have ztime {x} (hx : x ∈ Z) : τ x=w := by
    have xi : x∈V[v-1] := by simpa [Z,List.getD_eq_getElem?_getD,vi] using hx
    have ax : x∈A := (show unionSlots V=A from norm.1.2.2.1) ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem vi,xi⟩
    have vl' : (V.take v).length=v := by simp [vl]
    have iv : 0<(V.take v).reverse.length := by rw [List.length_reverse,vl'];exact vp
    have si : U₂.length<s.length := by omega
    have h : x∈s[U₂.length] := by simpa only [s,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_reverse,vl',Nat.sub_zero,List.getElem_take] using xi
    have tm : localTime s x=U₂.length+1 := slot_time fs.2.1 si h
    rw [localA ax,tm];dsimp [w];omega
  have xlt {x} (hx : x∈xLeft) : τ x=lo+a₂ := by
    by_cases z : a₂=0
    · simpa only [xLeft,z,if_true,Nat.add_zero] using leftTime (show x∈rightSlot by simpa [xLeft,z] using hx)
    · exact z₂ (by omega) (by omega) (show x∈U₂.getD (a₂-1) ∅ by simpa only [xLeft,if_neg z] using hx)
  have xrt {x} (hx : x∈xRight) : τ x=lo+b₂ := by
    by_cases z : b₂=U₂.length+1
    · have h := ztime (show x∈Z by simpa only [xRight,if_pos z,Z] using hx)
      dsimp [w] at h;omega
    · exact z₂ (by omega) (by omega) (show x∈U₂.getD (b₂-1) ∅ by simpa only [xRight,if_neg z] using hx)
  have atomic (a : Atom N) (ha : a.Valid m) : a.eval prec rank ∈ layer 1 := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom a,ha,le_rfl,rfl⟩)
  have flipSize (j) (jl : 1≤j) (ju : j≤U.length) : (row j).card=m := by
    have i : j-1<U.length := by omega
    simpa only [row,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some] using (uf.1 _ (List.getElem_mem i)).1
  have rsSize : rightSlot.card=m := by
    by_cases eq : q=U.length+1
    · have i : center-1<normalized.length := by omega
      simpa only [rightSlot,if_pos eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some] using (original.1 _ (List.getElem_mem i)).1
    · simpa only [rightSlot,if_neg eq] using flipSize q (by omega) (by omega)
  have lsSize : leftSlot.card=m := by
    by_cases eq : p=0
    · simpa only [leftSlot,if_pos eq] using (complete.1 finalSlot (List.mem_append_right _ List.mem_cons_self)).1
    · simpa only [leftSlot,if_neg eq] using flipSize p (by omega) (by omega)
  have xlSize : xLeft.card=m := by
    by_cases eq : a₂=0
    · simpa only [xLeft,if_pos eq] using rsSize
    · simpa only [xLeft,if_neg eq] using zcard a₂ (by omega) (by omega)
  have zSize : Z.card=m := by simpa only [Z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem vi,Option.getD_some] using (norm.1.1 _ (List.getElem_mem vi)).1
  have xrSize : xRight.card=m := by
    by_cases eq : b₂=U₂.length+1
    · simpa only [xRight,if_pos eq,Z] using zSize
    · simpa only [xRight,if_neg eq] using zcard b₂ (by omega) (by omega)
  have gCost : grouped (m+4) 2 (first ∪ second) := by
    obtain ⟨f,hv,hl,he⟩ := (Finset.mem_filter.mp cost).2
    refine ⟨first ∪ second,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.union f (.atom (.succ rightSlot)),⟨hv,rsSize⟩,show f.leaves+1 ≤ m+4 by omega,?_⟩),[],Or.inl le_rfl,by simp,rfl⟩
    change f.eval prec rank ∪ second=first∪second;rw [he]
  let rankLow := Finset.univ.filter fun x => rank x ≤ k₂
  let Lglobal := A ∩ ((Finset.univ \ second) ∩ rankLow)
  have rLow : rankLow ∈ atom := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(.atom (.rankSuffix (k₂+1)) : Formula N).compl,⟨by omega,by omega⟩,le_rfl,by ext; simp [rankLow,Atom.eval,Formula.eval,Atom.rankSuffixSet]⟩)
  have known {x} (e : x∈E₂) : x∈Lglobal ↔ x∈low₂  := by
    change (x∈ A ∩ ((Finset.univ \ second) ∩ rankLow)) ↔ x∈low₂
    rw [Finset.mem_inter];simp only [(part e).1,true_and];exact (e2mem e).symm
  have lateV {x} (xe : x∈E₂) : v<localTime V x := by
    obtain ⟨A,hA,xa⟩ := (union_mem _ _).mp xe;obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
    have vi : v+i<V.length := by simp only [List.length_drop] at hi;omega
    have tt := slot_time norm.1.2.1 vi (x := x) (by simpa only [List.getElem_drop] using xa);omega
  have coverL {x} (ax : x∈A) (no : x∉second) : x∈predCone prec leftSlot := firstCovered (Finset.mem_sdiff.mpr ⟨ax,fun xq => no (cover (Finset.mem_inter.mpr ⟨ax,xq⟩))⟩)
  have highSide {x} (xx : x∈X) (no : x∉Lglobal) : x∈predCone prec xRight := by
    have e := xl xx;have high := mt (known e).mpr no
    by_cases endp : b₂=U₂.length+1
    · have kN := terminal₂ endp;have all : x∈second := by by_contra not;apply high;apply (e2mem e).mpr;exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,not⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kN ▸ (hr.1 x).2⟩⟩
      exact (show xRight=Z from if_pos endp) ▸ centerSep.2.2.2.2 x (Finset.mem_inter.mpr ⟨(part e).1,all⟩) (lateV e)
    · have ss' : Separates prec U₂ low₂ b₂ := sb₂ (by omega)
      have xx' := (xspan x).mp xx;have := localA (part e).1;have := (part e).2
      simpa only [xRight,if_neg endp] using ss'.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨d₂ ▸ e,high⟩) (show localTime U₂ x<b₂ by omega)
  have notIn {x} (ax : x∈A) (no : x∉E₂) : localTime V x ≤ v ∧ localTime s x + localTime V x = V.length+1 := by
    obtain ⟨i,il,xi⟩ := location (s := V) (x := x) (unionV ▸ ax)
    have iv : i<v := by
      by_contra! h;have j : i-v<(V.drop v).length := by simp;omega
      exact no ((union_mem _ _).mpr ⟨_,List.getElem_mem j,by simpa only [List.getElem_drop,show v+(i-v)=i by omega] using xi⟩)
    have cutLen : (V.take v).length=v := by simp [vl]
    let j := v-1-i
    have jr : j<(V.take v).reverse.length := by simp only [List.length_reverse,cutLen];dsimp [j];omega
    have sj : U₂.length+j<s.length := by change _ < (U₂++(V.take v).reverse).length;simp only [List.length_append];omega
    have revMem : x∈(V.take v).reverse[j] := by simpa only [List.getElem_reverse,cutLen,show v-1-j=i by dsimp [j];omega,List.getElem_take] using xi
    have sx : x∈s[U₂.length+j] := by simpa [s,List.getElem_append_right] using revMem
    rw [slot_time fs.2.1 sj sx,slot_time norm.1.2.1 il xi];dsimp [j];omega
  have centerLate (x) (lx : x∈Lglobal) (late : w ≤ τ x) : x∈weakSuccCone prec Z := by
    obtain ⟨ax,low⟩ := Finset.mem_inter.mp lx;have no := (Finset.mem_sdiff.mp (Finset.mem_inter.mp low).1).2
    have inside := localA ax
    have ne : x∉E₂ := by intro e; obtain ⟨i,il,xi⟩ := location (d₂ ▸ e);have et := (part e).2;have it := slot_time uf₂.2.1 il xi;dsimp [w] at late;clear * - et it inside late il;omega
    obtain ⟨le,tm⟩ := notIn ax ne
    rcases le.lt_or_eq with lt|eq
    · exact Finset.mem_union_left _ (centerSep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨unionV ▸ ax,fun h => no (Finset.mem_inter.mp h).2⟩) lt)
    · obtain ⟨i,il,xi⟩ := location (unionV ▸ ax);have et := slot_time norm.1.2.1 il xi;have same : v-1=i := by clear * - eq et;omega
      exact Finset.mem_union_right _ (by simpa only [Z,List.getD_eq_getElem?_getD,same,List.getElem?_eq_getElem il,Option.getD_some] using xi)
  have nodeX : node X := by
    refine ⟨τ,lo,lo+a₂,lo+b₂,hi,Lglobal,by omega,by omega,by omega,xspan,first∪second,gCost,predCone prec xRight,atomic (.pred _) xrSize,weakPredCone prec xLeft,atomic (.weakPred _) xlSize,?_,?_,?_,?_,?_,succCone prec xLeft,atomic (.succ _) xlSize,predCone prec leftSlot,atomic (.pred _) lsSize,weakSuccCone prec xRight,atomic (.weakSucc _) xrSize,?_,?_,?_,?_,Or.inr ⟨second,atomic (.succ _) rsSize,rankLow,rLow,weakSuccCone prec Z,atomic (.weakSucc _) zSize,w,by dsimp [w];omega,?_,?_,centerLate,?_⟩⟩
    · intro x hx;have e := xl hx;constructor
      · exact fun h l => notlow e h ((known e).mp l)
      · intro no;exact (Finset.mem_inter.mp (labelsX ▸ Finset.mem_sdiff.mpr ⟨hx,mt (known e).mpr no⟩)).2
    · intro x h;obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp h;exact highSide hx no
    · intro x h;obtain ⟨y,hy,xy⟩ := (Finset.mem_filter.mp h).2; exact xrt hy ▸ inc xy
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · obtain ⟨z,hz,xz⟩ := (Finset.mem_filter.mp h).2;exact xlt hz ▸ (inc xz).le
      · exact (xlt h).le
    · exact pastQ
    · intro x h; obtain ⟨xx,lx⟩ := Finset.mem_inter.mp h;have e := xl xx;have hx := (known e).mp lx
      refine Finset.mem_inter.mpr ⟨?_,coverL (part e).1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp lx).2).1).2⟩
      by_cases eq : a₂=0
      · have empty : low₂=∅ := by simpa only [if_pos eq] using sa₂
        exact (Finset.notMem_empty x (empty ▸ hx)).elim
      · have sp : Separates prec U₂ low₂ a₂ := by simpa only [if_neg eq] using sa₂
        have range := (xspan x).mp xx;have := localA (part e).1;have := (part e).2
        exact (show xLeft=U₂.getD (a₂-1) ∅ from if_neg eq) ▸ sp.2.2.2.2 x hx (by omega)
    · intro x h;obtain ⟨z,hz,zx⟩ := (Finset.mem_filter.mp h).2;exact xlt hz ▸ inc zx
    · intro x h;obtain ⟨z,hz,xz⟩ := (Finset.mem_filter.mp h).2;exact rightTime hz ▸ inc xz
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · obtain ⟨z,hz,zx⟩ := (Finset.mem_filter.mp h).2;exact xrt hz ▸ (inc zx).le
      · exact (xrt h).ge
    · intro x l u;have ax := (timeA x).mpr ⟨l,u⟩;simp [Lglobal,ax]
    · intro x h;rcases Finset.mem_union.mp h with h|h
      · obtain ⟨z,hz,zx⟩ := (Finset.mem_filter.mp h).2;exact ztime hz ▸ (inc zx).le
      · exact (ztime h).ge
    · intro x lx late early;have ax := (Finset.mem_inter.mp lx).1;have lt := localA ax;have e := memE ax (by dsimp [w] at early;omega)
      have et := (part e).2;have qb : b₂<U₂.length+1 := by dsimp [w] at early;omega
      rw [show xRight=U₂.getD (b₂-1) ∅ from if_neg qb.ne]
      rcases (show b₂ ≤ localTime U₂ x by omega).eq_or_lt with eq|gt
      · exact Finset.mem_union_right _ (rowAt e eq.symm)
      · exact Finset.mem_union_left _ ((sb₂ qb).2.2.2.2 x ((known e).mp lx) gt)
  have refinement := flat_carries_along_refinements rank A newG second (k₂+1) gcover
  obtain ⟨D,mem,other,split⟩ := expand_pruned_switch_with_exchange_invariant m prec hm hp rank hr seed finalSlot exterior history kind formula normalized center original complete sep dual U marks last Upri uf ulen whole pref ordOld endingOld ex marksOK links A agap different big p q k pq qb kb terminal psep qsep spare same full localQ globalQ past cover firstCovered birth a b d t V kept v hpri norm sorted ab bb db tb order ending vm centerSep atMarks chain U₂ more last₂ uf₂ len₂ ⟨A₁,B₁,set₁,set₂,sort₁,sort₂,order₂,normalized₂⟩ ord₂ end₂ ex₂ chain₂ marks₂ fs tne ord bounds keep cert a₂ b₂ k₂ ab₂ ub₂ hk₂ terminal₂ sa₂ sb₂ spare₂ bigX valid gcover gpast gup cost labels labelsX feasible timeA xspan (fun _ h => xlt h) (fun _ h => xrt h) onX (fun x q => pastQ x (qsub q)) exteriorNo exchange refinement
  exact ⟨D,mem,fun Y hy => by by_cases e : Y=X;exact e ▸ nodeX;exact other Y hy e,split⟩
