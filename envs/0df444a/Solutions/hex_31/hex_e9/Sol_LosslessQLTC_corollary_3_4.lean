-- Prove2me | solution 1 for LosslessQLTC.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:35:23.328571+00:00
-- url     : https://prove2.me/submissions/93a33ded-135d-4ac7-b327-0df27f46b471

import Mathlib
import Definitions.hex_16.hex_f3.Def_LosslessQLTC_Paths

namespace LosslessQLTC

theorem c34_type_mono {k : ℕ} (X : SquareComplex k) {y x : X.Vtx}
    (h : Relation.ReflTransGen X.up y x) : X.type y ⊆ X.type x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨i, -, hi⟩ := X.up_type hbc
    exact ih.trans (hi ▸ Finset.subset_insert _ _)

theorem c34_eq_of_type {k : ℕ} (X : SquareComplex k) {y x : X.Vtx}
    (h : Relation.ReflTransGen X.up y x) (ht : X.type x = X.type y) : y = x := by
  rcases h.cases_head with h | ⟨c, hyc, hcx⟩
  · exact h
  · obtain ⟨i, hi, hc⟩ := X.up_type hyc
    have := c34_type_mono X hcx
    have : i ∈ X.type y := ht ▸ this (hc ▸ Finset.mem_insert_self _ _)
    exact absurd this hi

theorem c34_bubble {k : ℕ} (X : SquareComplex k) {y x : X.Vtx}
    (h : Relation.ReflTransGen X.up y x) :
    ∀ i, i ∈ X.type x → i ∉ X.type y →
      ∃ z, X.up y z ∧ X.type z = insert i (X.type y) ∧ Relation.ReflTransGen X.up z x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro i h1 h2; exact absurd h1 h2
  | head hyc hcx ih =>
    rename_i y c
    intro i hix hiy
    obtain ⟨j, hjy, hc⟩ := X.up_type hyc
    by_cases hij : i = j
    · subst hij; exact ⟨c, hyc, hc, hcx⟩
    · have hic : i ∉ X.type c := by
        rw [hc, Finset.mem_insert]; exact fun h => h.elim hij hiy
      obtain ⟨z1, hcz, hz1, hz1x⟩ := ih i hix hic
      obtain ⟨b, hsq, -⟩ := X.complete_middle hyc hcz
      obtain ⟨-, hyb, -, hbz⟩ := X.square_up hsq
      have hne := X.square_type hsq
      obtain ⟨j', hj'y, hb⟩ := X.up_type hyb
      obtain ⟨j'', hj''b, hzb⟩ := X.up_type hbz
      have hmem : j' ∈ X.type z1 := by
        rw [hzb, hb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rw [hz1, hc, Finset.mem_insert, Finset.mem_insert] at hmem
      rcases hmem with h1 | h1 | h1
      · subst h1; exact ⟨b, hyb, hb, Relation.ReflTransGen.head hbz hz1x⟩
      · subst h1; exact absurd (hc.trans hb.symm) hne
      · exact absurd h1 hj'y

theorem c34_main {k : ℕ} (X : SquareComplex k) (x : X.Vtx) :
    ∀ (π : List (Fin k)) (y : X.Vtx), Relation.ReflTransGen X.up y x → π.Nodup →
      X.type x = π.toFinset ∪ X.type y → Disjoint π.toFinset (X.type y) →
      (fiber X y π x).Nonempty := by
  intro π
  induction π with
  | nil =>
    intro y hyx _ ht _
    simp only [List.toFinset_nil, Finset.empty_union] at ht
    have := c34_eq_of_type X hyx ht
    subst this
    refine ⟨fun _ => y, ?_⟩
    simp [fiber]
  | cons i π ih =>
    intro y hyx hnd ht hdisj
    rw [List.nodup_cons] at hnd
    have hix : i ∈ X.type x := by rw [ht]; simp
    have hiy : i ∉ X.type y := by
      intro h; exact Finset.disjoint_left.mp hdisj (by simp) h
    obtain ⟨z, hyz, hz, hzx⟩ := c34_bubble X hyx i hix hiy
    have ht' : X.type x = π.toFinset ∪ X.type z := by
      rw [ht, hz]; ext a; simp
    have hdisj' : Disjoint π.toFinset (X.type z) := by
      rw [hz, Finset.disjoint_insert_right]
      refine ⟨by simpa using hnd.1, ?_⟩
      exact Finset.disjoint_of_subset_left (by intro a; simp; tauto) hdisj
    obtain ⟨p, hp⟩ := ih z hzx hnd.2 ht' hdisj'
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp0, hpl, hps⟩ := hp
    refine ⟨Fin.cons y p, ?_⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨rfl, ?_, ?_⟩
    · have : (Fin.last ((i :: π).length) : Fin ((i :: π).length + 1)) =
          (Fin.last π.length).succ := rfl
      rw [this, Fin.cons_succ]; exact hpl
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · have e0 : (0 : Fin (i :: π).length).succ = (0 : Fin (π.length + 1)).succ := rfl
        have e1 : (0 : Fin (i :: π).length).castSucc = 0 := rfl
        rw [e0, e1, Fin.cons_succ, Fin.cons_zero, hp0]
        exact ⟨hyz, hz⟩
      · have e1 : (Fin.succ j' : Fin (i :: π).length).castSucc = j'.castSucc.succ := rfl
        rw [e1, Fin.cons_succ, Fin.cons_succ]
        exact hps j'

end LosslessQLTC

theorem solution {k : ℕ} (X : LosslessQLTC.SquareComplex k) (v : X.Vtx) (hv : X.type v = ∅)
    (I : Finset (Fin k)) (π : List (Fin k)) (hπ : LosslessQLTC.IsOrdering π I) (x : X.Vtx)
    (hx : x ∈ LosslessQLTC.LkType X v I) :
    (LosslessQLTC.fiber X v π x).Nonempty := by
  simp only [LosslessQLTC.LkType, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨ht, hr⟩ := hx
  apply LosslessQLTC.c34_main X x π v hr hπ.1
  · rw [ht, hv, hπ.2]; simp
  · rw [hv]; exact Finset.disjoint_empty_right _
