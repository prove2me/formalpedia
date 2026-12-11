-- Prove2me | solution 1 for Abuhlail2026.lemma_3_19
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:21:50.421114+00:00
-- url     : https://prove2.me/submissions/83ecfeb1-0f48-435d-81d2-2f0edf21bbbe

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane172Abu

open Abuhlail2026

variable {S : Type*} (R : Demiring S)

theorem add4 (a b c d : S) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
    R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem subset_subClosure_of_isIdeal {A : Set S} (hA : R.IsIdeal A) :
    A ⊆ R.subClosure A := by
  obtain ⟨hne, hadd, -⟩ := hA
  obtain ⟨a0, ha0⟩ := hne
  intro s hs
  exact ⟨a0, ha0, R.add s a0, hadd s hs a0 ha0, rfl⟩

theorem isIdeal_subClosure {A : Set S} (hA : R.IsIdeal A) :
    R.IsIdeal (R.subClosure A) := by
  obtain ⟨hne, hadd, habs⟩ := hA
  have hsub : A ⊆ R.subClosure A := subset_subClosure_of_isIdeal R ⟨hne, hadd, habs⟩
  refine ⟨hne.mono hsub, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a1, ha1, a1', ha1', h1⟩ := hx
    obtain ⟨a2, ha2, a2', ha2', h2⟩ := hy
    refine ⟨R.add a1 a2, hadd a1 ha1 a2 ha2, R.add a1' a2', hadd a1' ha1' a2' ha2', ?_⟩
    rw [add4 R x y a1 a2, h1, h2]
  · intro s a ha
    obtain ⟨x, hx, x', hx', h⟩ := ha
    constructor
    · refine ⟨R.mul s x, (habs s x hx).1, R.mul s x', (habs s x' hx').1, ?_⟩
      rw [← R.left_distrib s a x, h]
    · refine ⟨R.mul x s, (habs s x hx).2, R.mul x' s, (habs s x' hx').2, ?_⟩
      rw [← R.right_distrib a x s, h]

theorem lemma_3_19_proof :
    (R.IsKBounded → R.IsMaxSubtractive) ∧
      (R.IsCoatomic → (R.IsKBounded ↔ R.IsMaxSubtractive)) := by
  have hforward : R.IsKBounded → R.IsMaxSubtractive := by
    intro hKB m hm
    obtain ⟨hmI, hmne, hmmax⟩ := hm
    refine ⟨hmI.1, ?_⟩
    have hI : R.IsIdeal (R.subClosure m) := isIdeal_subClosure R hmI
    have hsub : m ⊆ R.subClosure m := subset_subClosure_of_isIdeal R hmI
    have hprop : R.subClosure m ≠ Set.univ := hKB m hmI hmne
    rcases hmmax (R.subClosure m) hI hsub with h | h
    · rw [h]
    · exact absurd h hprop
  refine ⟨hforward, fun hCoa => ⟨hforward, ?_⟩⟩
  intro hMS I hII hIne
  by_contra hcon
  obtain ⟨m, hmmax, hIm⟩ := hCoa I hII hIne
  have hsub : R.subClosure m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ R.subClosure I := hcon ▸ Set.mem_univ x
    obtain ⟨a, ha, a', ha', h⟩ := hx
    exact ⟨a, hIm ha, a', hIm ha', h⟩
  have hsm : R.IsSubtractive m := hMS m hmmax
  exact hmmax.2.1 (Set.eq_univ_of_forall fun x => hsm.2 (hsub ▸ Set.mem_univ x))

theorem solution :
    (R.IsKBounded → R.IsMaxSubtractive) ∧
      (R.IsCoatomic → (R.IsKBounded ↔ R.IsMaxSubtractive)) :=
  lemma_3_19_proof R

end Lane172Abu

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) :
    (R.IsKBounded → R.IsMaxSubtractive) ∧
      (R.IsCoatomic → (R.IsKBounded ↔ R.IsMaxSubtractive)) :=
  Lane172Abu.solution R
