-- Prove2me | solution 1 for Gabric2026.rall_ge_factorial
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:04:02.450328+00:00
-- url     : https://prove2.me/submissions/30a26d3c-bb83-490b-a861-6f9db8073a95

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem mem_factors {α : Type*} [DecidableEq α] (u w : List α) : u ∈ factors w ↔ u <:+: w := by
  simp only [factors, List.mem_toFinset, List.mem_flatMap, List.mem_tails, List.mem_inits]
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨t, ht, hu⟩
    exact ⟨t, hu, ht⟩
  · rintro ⟨t, hu, ht⟩
    exact ⟨t, ht, hu⟩

theorem pal_suffix_infix {α : Type*} (w : List α) (a : α) (u v : List α) (hu : u.reverse = u)
    (hv : v.reverse = v) (huv : u <:+ v) (hlt : u.length < v.length) (hvw : v <:+ w ++ [a]) :
    u <:+: w := by
  have hpre : u <+: v := by
    have h := List.reverse_prefix.2 huv
    rwa [hu, hv] at h
  rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
  · simp at hlt
  rw [List.concat_eq_append] at hpre hvw hlt
  have hv'w : v' <:+ w := by
    have h := List.reverse_prefix.2 hvw
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at h
    exact List.reverse_prefix.1 (List.cons_prefix_cons.1 h).2
  have hu' : u <+: v' := by
    rcases List.prefix_concat_iff.1 hpre with h | h
    · subst h
      simp at hlt
    · exact h
  exact hu'.isInfix.trans hv'w.isInfix

theorem djp_bound {α : Type*} [DecidableEq α] (w : List α) : (palFactors w).card ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [palFactors, factors]
  | append_singleton w a ih =>
    have hsd : (palFactors (w ++ [a]) \ palFactors w).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_sdiff, palFactors, Finset.mem_filter, mem_factors] at hx hy
      obtain ⟨⟨hxi, hxne, hxp⟩, hxn⟩ := hx
      obtain ⟨⟨hyi, hyne, hyp⟩, hyn⟩ := hy
      have hxs : x <:+ w ++ [a] :=
        (List.infix_concat_iff.1 hxi).resolve_right (fun h => hxn ⟨h, hxne, hxp⟩)
      have hys : y <:+ w ++ [a] :=
        (List.infix_concat_iff.1 hyi).resolve_right (fun h => hyn ⟨h, hyne, hyp⟩)
      rcases List.suffix_or_suffix_of_suffix hxs hys with h | h
      · rcases Nat.lt_or_ge x.length y.length with hl | hl
        · exact (hxn ⟨pal_suffix_infix w a x y hxp hyp h hl hys, hxne, hxp⟩).elim
        · exact h.eq_of_length (le_antisymm h.length_le hl)
      · rcases Nat.lt_or_ge y.length x.length with hl | hl
        · exact (hyn ⟨pal_suffix_infix w a y x hyp hxp h hl hxs, hyne, hyp⟩).elim
        · exact (h.eq_of_length (le_antisymm h.length_le hl)).symm
    calc (palFactors (w ++ [a])).card
        ≤ (palFactors (w ++ [a]) \ palFactors w).card + (palFactors w).card :=
          Finset.card_le_card_sdiff_add_card
      _ ≤ 1 + w.length := by omega
      _ = (w ++ [a]).length := by simp only [List.length_append, List.length_singleton]; omega


/-- The word `σ(0) σ(1) ⋯ σ(k') σ(k')^{n-k'-1}`. -/
def permWord {k' : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin (k' + 1))) : List (Fin (k' + 1)) :=
  (List.finRange k').map (fun j => σ j.castSucc) ++ List.replicate (n - k') (σ (Fin.last k'))

theorem permWord_length {k' : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin (k' + 1))) (h : k' + 1 ≤ n) :
    (permWord n σ).length = n := by
  simp [permWord]
  omega

theorem permWord_getElem? {k' : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin (k' + 1))) (h : k' + 1 ≤ n)
    (j : Fin (k' + 1)) : (permWord n σ)[(j : ℕ)]? = some (σ j) := by
  unfold permWord
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rw [List.getElem?_append_left (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_finRange, Fin.val_last, Nat.sub_self]
    rw [List.getElem?_replicate]
    simp
    omega

theorem permWord_mem {k' : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin (k' + 1))) (h : k' + 1 ≤ n)
    (j : Fin (k' + 1)) : σ j ∈ permWord n σ :=
  List.mem_of_getElem? (permWord_getElem? n σ h j)

theorem permWord_rich {k' : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin (k' + 1))) (h : k' + 1 ≤ n) :
    IsRich (permWord n σ) := by
  unfold IsRich
  rw [permWord_length n σ h]
  apply le_antisymm
  · have := djp_bound (permWord n σ)
    rw [permWord_length n σ h] at this
    exact this
  · set c := σ (Fin.last k') with hc
    set S1 : Finset (List (Fin (k' + 1))) := Finset.univ.image (fun j => [σ j]) with hS1
    set S2 : Finset (List (Fin (k' + 1))) :=
      (Finset.range (n - k' - 1)).image (fun i => List.replicate (i + 2) c) with hS2
    have h1 : S1.card = k' + 1 := by
      rw [hS1, Finset.card_image_of_injective _ (fun a b hab => σ.injective (List.singleton_inj.1 hab)),
        Finset.card_univ, Fintype.card_fin]
    have h2 : S2.card = n - k' - 1 := by
      rw [hS2, Finset.card_image_of_injective _ (fun a b hab => by
        have := List.replicate_left_inj.1 hab
        omega), Finset.card_range]
    have hdis : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [hS1, Finset.mem_image] at hu1
      rw [hS2, Finset.mem_image] at hu2
      obtain ⟨j, _, rfl⟩ := hu1
      obtain ⟨i, _, hi⟩ := hu2
      have := congrArg List.length hi
      simp at this
    have hsub : S1 ∪ S2 ⊆ palFactors (permWord n σ) := by
      intro u hu
      rw [Finset.mem_union] at hu
      unfold palFactors
      rw [Finset.mem_filter, mem_factors]
      rcases hu with hu | hu
      · rw [hS1, Finset.mem_image] at hu
        obtain ⟨j, _, rfl⟩ := hu
        exact ⟨(List.singleton_infix_iff _ _).2 (permWord_mem n σ h j), by simp, by simp⟩
      · rw [hS2, Finset.mem_image] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        rw [Finset.mem_range] at hi
        refine ⟨?_, by simp, by simp⟩
        have hpre : List.replicate (i + 2) c <+: List.replicate (n - k') c := by
          rw [show List.replicate (n - k') c =
              List.replicate (i + 2) c ++ List.replicate (n - k' - (i + 2)) c by
            rw [← List.replicate_add]
            congr 1
            omega]
          exact List.prefix_append _ _
        exact hpre.isInfix.trans (List.suffix_append _ _).isInfix
    calc n = (S1 ∪ S2).card := by rw [Finset.card_union_of_disjoint hdis, h1, h2]; omega
      _ ≤ (palFactors (permWord n σ)).card := Finset.card_le_card hsub

theorem rall_ge_factorial_arch (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : k.factorial ≤ Rall k n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hn : k' + 1 ≤ n := hkn
  let f : Equiv.Perm (Fin (k' + 1)) → (Fin n → Fin (k' + 1)) :=
    fun σ i => (permWord n σ).getD i 0
  have hof : ∀ σ, List.ofFn (f σ) = permWord n σ := by
    intro σ
    apply List.ext_getElem (by simp [permWord_length n σ hn])
    intro i h1 h2
    simp [f, List.getElem?_eq_getElem h2]
  calc (k' + 1).factorial = (Finset.univ : Finset (Equiv.Perm (Fin (k' + 1)))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ Rall (k' + 1) n := by
        unfold Rall
        apply Finset.card_le_card_of_injOn f
        · intro σ _
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by rw [hof]; exact permWord_rich n σ hn, ?_⟩
          intro b
          have hm := permWord_mem n σ hn (σ.symm b)
          rw [Equiv.apply_symm_apply] at hm
          obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hm
          refine ⟨⟨i, by rwa [permWord_length n σ hn] at hi⟩, ?_⟩
          simp [f, List.getElem?_eq_getElem hi, hib]
        · intro σ _ τ _ hστ
          have hL : permWord n σ = permWord n τ := by rw [← hof, ← hof, hστ]
          apply Equiv.ext
          intro j
          have h1 := permWord_getElem? n σ hn j
          have h2 := permWord_getElem? n τ hn j
          rw [hL, h2] at h1
          exact (Option.some_inj.1 h1).symm

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : k.factorial ≤ Rall k n := by
  apply Gabric2026.rall_ge_factorial_arch <;> assumption
