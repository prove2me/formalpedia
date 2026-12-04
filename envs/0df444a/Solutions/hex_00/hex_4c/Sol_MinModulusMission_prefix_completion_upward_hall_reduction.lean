-- Prove2me | solution 1 for MinModulusMission.prefix_completion_upward_hall_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T14:35:58.731088+00:00
-- url     : https://prove2.me/submissions/ae3ddf5c-200b-4cb4-85aa-6ceb7c5a716f

import Mathlib

/-! Degree-preserving completion neighborhoods are antitone in their
squarefree prefix. Hall therefore only needs upward-closed source families.
This is a conditional reduction, not a proof of that Hall inequality. -/
set_option autoImplicit false
open Finset
open scoped Classical

namespace PrefixCompletionHall
variable {n : ℕ} {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]

noncomputable def coinCover (g : Fin n → G) (d : ℕ) : Finset G :=
  univ.filter (fun x => ∃ t : Multiset (Fin n), t.card=d ∧ (t.map g).sum=x)

noncomputable def cube (g : Fin n → G) (A : Finset (Fin n)) : Finset G :=
  A.powerset.image (fun S => ∑ i ∈ S, g i)

noncomputable def sources (A : Finset (Fin n)) (d : ℕ) : Finset (Finset (Fin n)) :=
  A.powerset.filter (fun S => S.Nonempty ∧ S.card<d)

noncomputable def neighbors (g : Fin n → G) (B : Finset G)
    (d : ℕ) (S : Finset (Fin n)) : Finset G :=
  univ.filter (fun x => x∉B ∧ ∃ t : Multiset (Fin n),
    t.card=d-S.card ∧ (∑ i ∈ S, g i)+(t.map g).sum=x)

theorem neighbors_antitone (g : Fin n → G) (B : Finset G) (d : ℕ)
    (S T : Finset (Fin n)) (hST : S⊆T) (hTd : T.card≤d) :
    neighbors g B d T ⊆ neighbors g B d S := by
  intro x hx
  obtain ⟨hxB,t,htc,hts⟩ := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,hxB,(T\S).val+t,?_,?_⟩
  · simp only [Multiset.card_add,Finset.card_val,card_sdiff_of_subset hST,htc]
    have := card_le_card hST
    omega
  · simp only [Multiset.map_add,Multiset.sum_add]
    change (∑ i ∈ S,g i)+((∑ i ∈ T\S,g i)+(t.map g).sum)=x
    rw [← add_assoc,add_comm (∑ i ∈ S, g i),sum_sdiff hST]
    exact hts

theorem neighbors_subset_cover (g : Fin n → G) (B : Finset G) (d : ℕ)
    (S : Finset (Fin n)) (hSd : S.card≤d) :
    neighbors g B d S ⊆ coinCover g d\B := by
  intro x hx
  obtain ⟨hxB,t,htc,hts⟩ := (mem_filter.mp hx).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,S.val+t,?_,?_⟩,hxB⟩
  · simp only [Multiset.card_add,Finset.card_val,htc]
    omega
  · rw [Multiset.map_add,Multiset.sum_add]
    change (∑ i ∈ S,g i)+(t.map g).sum=x
    exact hts

noncomputable def upwardClosure (L F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  L.filter (fun T => ∃ S∈F,S⊆T)

def Upward (L F : Finset (Finset (Fin n))) : Prop :=
  ∀ S∈F,∀ T∈L,S⊆T → T∈F

theorem subset_upwardClosure (L F : Finset (Finset (Fin n))) (hFL : F⊆L) :
    F⊆upwardClosure L F := by
  intro S hS
  exact mem_filter.mpr ⟨hFL hS,S,hS,Subset.rfl⟩

theorem upwardClosure_upward (L F : Finset (Finset (Fin n))) :
    Upward L (upwardClosure L F) := by
  intro S hS T hT hST
  obtain ⟨R,hR,hRS⟩ := (mem_filter.mp hS).2
  exact mem_filter.mpr ⟨hT,R,hR,hRS.trans hST⟩

theorem upwardClosure_neighbors (g : Fin n → G) (B : Finset G) (d : ℕ)
    (L F : Finset (Finset (Fin n))) (hFL : F⊆L)
    (hLd : ∀ S∈L,S.card≤d) :
    (upwardClosure L F).biUnion (neighbors g B d)=F.biUnion (neighbors g B d) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T,hT,hxT⟩ := mem_biUnion.mp hx
    obtain ⟨hTL,S,hS,hST⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨S,hS,neighbors_antitone g B d S T hST (hLd T hTL) hxT⟩
  · intro x hx
    obtain ⟨S,hS,hxS⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨S,subset_upwardClosure L F hFL hS,hxS⟩

theorem hall_iff_upward_hall (g : Fin n → G) (B : Finset G) (d : ℕ)
    (L : Finset (Finset (Fin n))) (hLd : ∀ S∈L,S.card≤d) :
    (∀ F⊆L,F.card≤(F.biUnion (neighbors g B d)).card) ↔
      (∀ F⊆L,Upward L F → F.card≤(F.biUnion (neighbors g B d)).card) := by
  constructor
  · intro h F hF _
    exact h F hF
  · intro h F hF
    have hh := h (upwardClosure L F) (filter_subset _ _) (upwardClosure_upward L F)
    rw [upwardClosure_neighbors g B d L F hF hLd] at hh
    exact (card_le_card (subset_upwardClosure L F hF)).trans hh

theorem matching_of_upward_hall (g : Fin n → G) (B : Finset G) (d : ℕ)
    (L : Finset (Finset (Fin n))) (hLd : ∀ S∈L,S.card≤d)
    (hH : ∀ F⊆L,Upward L F → F.card≤(F.biUnion (neighbors g B d)).card) :
    ∃ f : L → G,Function.Injective f ∧ ∀ S,f S∈neighbors g B d S.val := by
  have hh := (hall_iff_upward_hall g B d L hLd).mpr hH
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun S : L => neighbors g B d S.val)).mp
  intro U
  have hUL : U.image Subtype.val⊆L := by
    intro S hS
    obtain ⟨T,_,rfl⟩ := mem_image.mp hS
    exact T.property
  have h := hh (U.image Subtype.val) hUL
  have he : (U.image Subtype.val).biUnion (neighbors g B d)=
      U.biUnion (fun S => neighbors g B d S.val) := by
    ext x
    simp only [mem_biUnion,mem_image]
    constructor
    · rintro ⟨S,⟨T,hT,rfl⟩,hx⟩
      exact ⟨T,hT,hx⟩
    · rintro ⟨T,hT,hx⟩
      exact ⟨T.val,⟨T,hT,rfl⟩,hx⟩
  rw [card_image_of_injective _ Subtype.val_injective,he] at h
  exact h

theorem sources_card (A : Finset (Fin n)) (d : ℕ) (hd : 0<d) :
    (sources A d).card+1=∑ j∈range d,A.card.choose j := by
  let K := (range d).biUnion (fun j => A.powersetCard j)
  have hK (S : Finset (Fin n)) : S∈K ↔ S⊆A ∧ S.card<d := by
    simp only [K,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · rintro ⟨j,hj,hS,hcard⟩
      exact ⟨hS,hcard ▸ hj⟩
    · rintro ⟨hS,hc⟩
      exact ⟨S.card,hc,hS,rfl⟩
  have he : sources A d=K.erase ∅ := by
    ext S
    simp only [sources,mem_filter,mem_powerset,mem_erase,hK,nonempty_iff_ne_empty]
    tauto
  have hem : (∅ : Finset (Fin n))∈K := (hK ∅).mpr ⟨empty_subset _,by simpa using hd⟩
  rw [he,card_erase_add_one hem]
  have hdis : (range d : Set ℕ).PairwiseDisjoint (fun j => A.powersetCard j) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro S hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  simp only [K,card_biUnion hdis,card_powersetCard]

theorem outside_count_of_upward_hall (g : Fin n → G) (A : Finset (Fin n))
    (d : ℕ) (hd : 0<d)
    (hH : ∀ F⊆sources A d,Upward (sources A d) F →
      F.card≤(F.biUnion (neighbors g (cube g A) d)).card) :
    (∑ j∈range d,A.card.choose j)≤(coinCover g d\cube g A).card+1 := by
  have hs : Upward (sources A d) (sources A d) := fun _ _ _ hT _ => hT
  have hh := hH (sources A d) Subset.rfl hs
  have hsub : (sources A d).biUnion (neighbors g (cube g A) d)⊆
      coinCover g d\cube g A := by
    intro x hx
    obtain ⟨S,hS,hxS⟩ := mem_biUnion.mp hx
    exact neighbors_subset_cover g (cube g A) d S (mem_filter.mp hS).2.2.le hxS
  rw [← sources_card A d hd]
  exact Nat.add_le_add_right (hh.trans (card_le_card hsub)) 1

end PrefixCompletionHall

open PrefixCompletionHall

theorem solution (n N : ℕ) [NeZero N] (g : Fin n → ZMod N) (q : Fin n)
    (d : ℕ) (hd : 0<d) :
    let b := fun i => g i-g q
    let A := (Finset.univ : Finset (Fin n)).erase q
    let B := A.powerset.image (fun S => ∑ i∈S,b i)
    let C := fun j => (Finset.univ : Finset (ZMod N)).filter
      (fun x => ∃ t : Multiset (Fin n),t.card=j ∧ (t.map b).sum=x)
    let L := A.powerset.filter (fun S => S.Nonempty ∧ S.card<d)
    let E := fun S : Finset (Fin n) => (Finset.univ : Finset (ZMod N)).filter
      (fun x => x∉B ∧ ∃ t : Multiset (Fin n),
        t.card=d-S.card ∧ (∑ i∈S,b i)+(t.map b).sum=x)
    (∀ F⊆L,(∀ S∈F,∀ T∈L,S⊆T → T∈F) → F.card≤(F.biUnion E).card) →
      (∃ f : L → ZMod N,Function.Injective f ∧ ∀ S,f S∈E S.val) ∧
      (∑ j∈Finset.range d,(n-1).choose j)≤(C d\B).card+1 := by
  dsimp only
  intro hH
  have hH' : ∀ F⊆sources (univ.erase q) d,Upward (sources (univ.erase q) d) F →
    F.card≤(F.biUnion (neighbors (fun i => g i-g q)
      (cube (fun i => g i-g q) (univ.erase q)) d)).card := by
    dsimp [sources,Upward,neighbors,cube]
    exact hH
  have hm := matching_of_upward_hall (fun i => g i-g q)
    (cube (fun i => g i-g q) (univ.erase q)) d (sources (univ.erase q) d)
    (fun S hS => (mem_filter.mp hS).2.2.le) hH'
  have hc := outside_count_of_upward_hall (fun i => g i-g q) (univ.erase q) d hd hH'
  constructor
  · simpa only [sources,neighbors,cube] using hm
  · simpa only [card_erase_of_mem (mem_univ q),card_univ,Fintype.card_fin,coinCover,cube] using hc

#print axioms solution
