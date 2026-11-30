-- Prove2me | Definitions.hex_1e.hex_a9.Def_MarkovScatteringCharged_Interleavings
-- name    : MarkovScatteringCharged_Interleavings
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:40.855511+00:00
-- url     : https://prove2.me/theorems/1ea91dee-9210-48a1-8caa-2f8a86a755e1
-- title:
--   Shared-site coefficient context · Interleavings
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/Interleavings.lean

import Definitions.hex_47.hex_38.Def_MarkovScatteringCharged_Orderings
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.List.Nodup

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

/-- All merges of two lists that preserve the order within each list. -/
def shuffles : List V → List V → Finset (List V)
  | [], v => {v}
  | a :: u, [] => {a :: u}
  | a :: u, b :: v =>
      (shuffles u (b :: v)).map (prependLetter a) ∪ (shuffles (a :: u) v).map (prependLetter b)
termination_by u v => u.length + v.length

@[simp] theorem shuffles_nil_left (v : List V) : shuffles [] v = {v} := by
  rw [shuffles]

@[simp] theorem shuffles_nil_right (u : List V) : shuffles u [] = {u} := by
  cases u <;> rw [shuffles]

/-- For different leading letters, the two ways to choose a leading letter give disjoint sums. -/
theorem sum_shuffles_cons [AddCommMonoid K] (f : List V → K) (a b : V)
    (u v : List V) (hab : a ≠ b) :
    (∑ l ∈ shuffles (a :: u) (b :: v), f l) =
      (∑ l ∈ shuffles u (b :: v), f (a :: l)) + ∑ l ∈ shuffles (a :: u) v, f (b :: l) := by
  rw [shuffles, Finset.sum_union]
  · simp only [Finset.sum_map]
    rfl
  · rw [Finset.disjoint_left]
    intro l hl hr
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hl
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hr
    exact hab (List.cons.inj (ht.trans hw.symm)).1

private theorem cons_mem_shuffles_left {a : V} {u v l : List V} (hl : l ∈ shuffles u v) :
    a :: l ∈ shuffles (a :: u) v := by
  cases v with
  | nil => simpa using hl
  | cons b v => rw [shuffles]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem cons_mem_shuffles_right {b : V} {u v l : List V} (hl : l ∈ shuffles u v) :
    b :: l ∈ shuffles u (b :: v) := by
  cases u with
  | nil => simpa using hl
  | cons a u => rw [shuffles]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem mem_shuffles_partition (p : V → Bool) (l : List V) :
    l ∈ shuffles (l.filter p) (l.filter (fun x => !(p x))) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a with
    | false => simpa [List.filter_cons, hp] using cons_mem_shuffles_right (b := a) ih
    | true => simpa [List.filter_cons, hp] using cons_mem_shuffles_left (a := a) ih

private theorem perm_of_mem_shuffles (u v : List V) {l : List V} (hl : l ∈ shuffles u v) :
    l.Perm (u ++ v) := by
  cases u with
  | nil =>
    have he : l = v := by simpa using hl
    subst l
    simp
  | cons a u =>
    cases v with
    | nil =>
      have he : l = a :: u := by simpa using hl
      subst l
      simp
    | cons b v =>
      rw [shuffles, Finset.mem_union] at hl
      rcases hl with hl | hl
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        exact (perm_of_mem_shuffles u (b :: v) ht).cons a
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        exact ((perm_of_mem_shuffles (a :: u) v ht).cons b).trans List.perm_middle.symm
termination_by u.length + v.length

/-- The letters of a merge are the union of the letters of its two input lists. -/
theorem toFinset_of_mem_shuffles {u v l : List V} (hl : l ∈ shuffles u v) :
    l.toFinset = u.toFinset ∪ v.toFinset := by
  rw [List.toFinset_eq_of_perm _ _ (perm_of_mem_shuffles u v hl), List.toFinset_append]

private theorem filters_of_mem_shuffles (p : V → Bool) (u v : List V) {l : List V}
    (hu : ∀ x ∈ u, p x = true) (hv : ∀ x ∈ v, p x = false) (hl : l ∈ shuffles u v) :
    l.filter p = u ∧ l.filter (fun x => !(p x)) = v := by
  cases u with
  | nil =>
    have he : l = v := by simpa using hl
    subst l
    exact ⟨List.filter_eq_nil_iff.mpr (fun x hx => by simp [hv x hx]),
      List.filter_eq_self.mpr (fun x hx => by simp [hv x hx])⟩
  | cons a u =>
    cases v with
    | nil =>
      have he : l = a :: u := by simpa using hl
      subst l
      exact ⟨List.filter_eq_self.mpr hu,
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hu x hx])⟩
    | cons b v =>
      have ha : p a = true := hu a (by simp)
      have hb : p b = false := hv b (by simp)
      rw [shuffles, Finset.mem_union] at hl
      rcases hl with hl | hl
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨hleft, hright⟩ :=
          filters_of_mem_shuffles p u (b :: v) (fun x hx => hu x (by simp [hx])) hv ht
        change List.filter p (a :: t) = a :: u ∧ List.filter (fun x => !p x) (a :: t) = b :: v
        simp [ha, hleft, hright]
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨hleft, hright⟩ :=
          filters_of_mem_shuffles p (a :: u) v hu (fun x hx => hv x (by simp [hx])) ht
        change List.filter p (b :: t) = a :: u ∧ List.filter (fun x => !p x) (b :: t) = b :: v
        simp [hb, hleft, hright]
termination_by u.length + v.length

/-- A merge of orders on disjoint supports recovers both orders by filtering. -/
theorem filters_of_orders (A B : Finset V) (hAB : Disjoint A B)
    {u v l : List V} (hu : u ∈ orders A) (hv : v ∈ orders B) (hl : l ∈ shuffles u v) :
    l.filter (fun x => decide (x ∈ A)) = u ∧ l.filter (fun x => !decide (x ∈ A)) = v := by
  apply filters_of_mem_shuffles _ u v _ _ hl
  · intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [((mem_orders A u).mp hu).2] at hm
    simp [hm]
  · intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [((mem_orders B v).mp hv).2] at hm
    have hn : x ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hm
    simp [hn]

/-- Orders on the union are exactly the merges of pairs of orders on the parts. -/
theorem orders_union_eq (A B : Finset V) (hAB : Disjoint A B) :
    orders (A ∪ B) = ((orders A) ×ˢ (orders B)).biUnion
      (fun uv => shuffles uv.1 uv.2) := by
  ext l
  rw [mem_orders, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, he⟩
    let p : V → Bool := fun x => decide (x ∈ A)
    refine ⟨(l.filter p, l.filter (fun x => !(p x))), Finset.mem_product.mpr ⟨?_, ?_⟩,
      mem_shuffles_partition p l⟩
    · apply (mem_orders _ _).mpr
      refine ⟨hn.filter _, ?_⟩
      ext x
      simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq]
      have hl : x ∈ l ↔ x ∈ A ∪ B := by rw [← he, List.mem_toFinset]
      rw [hl, Finset.mem_union]
      tauto
    · apply (mem_orders _ _).mpr
      refine ⟨hn.filter _, ?_⟩
      ext x
      simp only [List.mem_toFinset, List.mem_filter, p, Bool.not_eq_true', decide_eq_false_iff_not]
      have hl : x ∈ l ↔ x ∈ A ∪ B := by rw [← he, List.mem_toFinset]
      rw [hl, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hn⟩
        · exact (hn ha).elim
        · exact hb
      · intro hb
        exact ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp hAB ha hb⟩
  · rintro ⟨⟨u, v⟩, huv, hl⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hnu, heu⟩ := (mem_orders A u).mp hu
    obtain ⟨hnv, hev⟩ := (mem_orders B v).mp hv
    refine ⟨(perm_of_mem_shuffles u v hl).nodup_iff.mpr ?_, ?_⟩
    · rw [List.nodup_append']
      refine ⟨hnu, hnv, ?_⟩
      intro x hxu hxv
      have ha : x ∈ A := heu ▸ List.mem_toFinset.mpr hxu
      have hb : x ∈ B := hev ▸ List.mem_toFinset.mpr hxv
      exact Finset.disjoint_left.mp hAB ha hb
    · rw [toFinset_of_mem_shuffles hl, heu, hev]

/-- Orders of a disjoint union are uniquely indexed by the two restricted orders and their merge. -/
theorem sum_orders_interleavings [AddCommMonoid K] (f : List V → K)
    (A B : Finset V) (hAB : Disjoint A B) :
    (∑ l ∈ orders (A ∪ B), f l) =
      ∑ u ∈ orders A, ∑ v ∈ orders B, ∑ l ∈ shuffles u v, f l := by
  conv_lhs => rw [orders_union_eq A B hAB]
  rw [Finset.sum_biUnion, Finset.sum_product]
  intro uv huv uw huw hne
  rw [Function.onFun, Finset.disjoint_left]
  intro l hl hw
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  obtain ⟨hu', hv'⟩ := Finset.mem_product.mp huw
  obtain ⟨hleft, hright⟩ := filters_of_orders A B hAB hu hv hl
  obtain ⟨hleft', hright'⟩ := filters_of_orders A B hAB hu' hv' hw
  exact hne (Prod.ext (hleft.symm.trans hleft') (hright.symm.trans hright'))

end MarkovScattering


