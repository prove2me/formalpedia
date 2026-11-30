-- Prove2me | solution 1 for MarkovScattering.WordGeometry.irreducible_iff_interior
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:33:21.410494+00:00
-- url     : https://prove2.me/submissions/a8352ef2-c2ea-46da-83b5-68106c7d4047

import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry
namespace MarkovScattering.WordChain
variable {m : ℕ}
theorem exists_letters (S : Finset (Fin m)) (hS : S ≠ Finset.univ) :
    ∃ w : State m, letters w = S := by
  have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hS⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  exact ⟨⟨S.toList, S.nodup_toList, by simpa using hc⟩, S.toList_toFinset⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem root_reaches (D : Finset (Fin m) → K) (C : K) (hm : 0 < m) (w : State m) :
    Relation.ReflTransGen (fun x y => 0 < kernel D C x y) (root hm) w := by
  by_cases hw : w.val = []
  · have he : w = root hm := Subtype.ext hw
    rw [he]
  · refine (root_reaches D C hm (parent w)).tail ?_
    rw [kernel_append D C (parent_child w hw)]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr hm)
termination_by w.val.length
decreasing_by
  have := child_length (parent_child w hw)
  omega

omit [IsStrictOrderedRing K] in
/-- A vanishing erasure entry prevents a positive transition out of the descendants. -/
theorem descendants_closed (D : Finset (Fin m) → K) (C : K) (w : State m)
    (hZero : D (letters w) = 0) {x y : State m}
    (hxy : 0 < kernel D C x y) (hx : ∃ t, t ++ w.val = x.val) :
    ∃ t, t ++ w.val = y.val := by
  by_cases he : x = y
  · simpa only [he] using hx
  · by_cases ha : Child x y
    · have ht := congrArg Subtype.val ha.2
      change y.val.tail = x.val at ht
      obtain ⟨t, ht'⟩ := hx
      rcases hy : y.val with _ | ⟨a, u⟩
      · exact (ha.1 hy).elim
      · exact ⟨a :: t, by simpa [hy] using congrArg (List.cons a) (ht'.trans (by
          simpa [hy] using ht.symm))⟩
    · by_cases hd : Child y x
      · have ht := congrArg Subtype.val hd.2
        change x.val.tail = y.val at ht
        obtain ⟨t, hh⟩ := hx
        cases t with
        | nil =>
          have hwx : w = x := Subtype.ext hh
          rw [kernel_erase D C hd, ← hwx, eraseRate, hZero, zero_div] at hxy
          exact (lt_irrefl _ hxy).elim
        | cons a t =>
          rw [← hh] at ht
          exact ⟨t, ht⟩
      · rw [kernel_off_edge D C he ha hd] at hxy
        exact (lt_irrefl _ hxy).elim

omit [IsStrictOrderedRing K] in
/-- A zero erasure slack traps every positive path started at that word in its
descendant subtree. In particular, it blocks the path back to the root. -/
theorem not_reaches_root_of_zero (D : Finset (Fin m) → K) (C : K) (hm : 0 < m)
    (w : State m) (hword : w.val ≠ []) (hZero : D (letters w) = 0) :
    ¬ Relation.ReflTransGen (fun x y => 0 < kernel D C x y) w (root hm) := by
  intro h
  have reachesDescendant {x : State m}
      (h : Relation.ReflTransGen (fun x y => 0 < kernel D C x y) w x) :
      ∃ t, t ++ w.val = x.val := by
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hxy ih => exact descendants_closed D C w hZero hxy ih
  obtain ⟨t, ht⟩ := reachesDescendant h
  change t ++ w.val = [] at ht
  exact hword (List.append_eq_nil_iff.mp ht).2

end MarkovScattering.WordChain
theorem solution {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (y : Fin m → K)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hR : InRegion c y) :
    (∀ w v, Relation.ReflTransGen
      (fun x z => 0 < WordChain.kernel (slack c y) (scale c) x z) w v) ↔
      InInterior c y := by
  have hm₀ : 0 < m := by omega
  constructor
  · intro hQ S hn hp hi
    have h0 := hR S hn hp hi
    by_contra! h
    obtain ⟨w, hw⟩ := WordChain.exists_letters S hp
    have hword : w.val ≠ [] := by
      intro hnil
      exact hn.ne_empty (by simpa [WordChain.letters, hnil] using hw.symm)
    have hZero : slack c y (WordChain.letters w) = 0 := by
      rw [hw]
      exact le_antisymm h h0
    exact WordChain.not_reaches_root_of_zero _ _ hm₀ w hword hZero (hQ _ _)
  · intro hi w v
    exact (WordChain.reaches_root _ _ (positiveSlacks c y hm hc hi) hm₀ w).trans
      (WordChain.root_reaches _ _ hm₀ v)
