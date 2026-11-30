-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.source_least_witness_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:06:00.427285+00:00
-- url     : https://prove2.me/submissions/f4b9a636-1a99-487e-9ad9-417ef0f88731

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_a7.hex_63.Thm_StudentTeacher976_Adaptivity_next_level_least_witness_search

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SourceLeastWitness
open QAdvFew.PoQOracle

theorem words_spec (n : ℕ) (w : Word) : w∈wordsOfLength n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength,ih]

theorem words_sorted (n : ℕ) : (wordsOfLength n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply ih.imp
      intro a b hab
      rcases lt_or_eq_of_le hab with hab | rfl
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hab⟩))
      · exact le_rfl
    · apply List.pairwise_map.mpr
      apply ih.imp
      intro a b hab
      rcases lt_or_eq_of_le hab with hab | rfl
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hab⟩))
      · exact le_rfl
    · intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inl (Bool.lt_iff.mpr ⟨rfl,rfl⟩)))

theorem sorted_find_min (l : List Word) (p : Word → Bool)
    (hs : l.Pairwise (· ≤ ·)) (a w : Word)
    (hf : l.find? p=some a) (hw : w∈l) (hp : p w=true) : a ≤ w := by
  induction l with
  | nil => simp at hf
  | cons b l ih =>
    obtain ⟨hsb,hsl⟩ := List.pairwise_cons.mp hs
    cases hb : p b
    · have htail : l.find? p=some a := by simpa [List.find?_cons,hb] using hf
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        simp [hb] at hp
      · exact ih hsl htail hw
    · have he : b=a := by simpa [List.find?_cons,hb] using hf
      subst a
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact le_rfl
      · exact hsb w hw

theorem some_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (x w : Word) (h : leastWitness W x=some w) :
    w.length=W.length.eval x.length ∧ W.test x w := by
  classical
  have hf : (wordsOfLength (W.length.eval x.length)).find? (fun y => decide (W.test x y))=some w := h
  have htest := List.find?_some hf
  exact ⟨(words_spec _ _).mp (List.mem_of_find?_eq_some hf),by simpa using htest⟩

theorem alignment (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=W.length.eval x.length ∧
        ((D x).headD false=true ↔ x∈L) ∧
        leastWitness W x=(if (D x).headD false=true then some (G x) else none) := by
  classical
  obtain ⟨D,G,hD,hG,hGs⟩ := next_level_least_witness_search i W.test W.efficient W.length
  refine ⟨D,G,hD,hG,?_⟩
  intro x
  refine ⟨(hGs x).1,(hGs x).2.1.trans (W.represents x).symm,?_⟩
  cases hd : (D x).headD false
  · simp only [Bool.false_eq_true,if_false]
    cases ho : leastWitness W x with
    | none => rfl
    | some v =>
      obtain ⟨hvlen,hv⟩ := some_valid W x v ho
      have hh := (hGs x).2.1.mpr ⟨v,hvlen,hv⟩
      have he : false=true := hd.symm.trans hh
      cases he
  · simp only [if_true]
    have hvalid := (hGs x).2.2.1 hd
    have hmem : G x∈wordsOfLength (W.length.eval x.length) := (words_spec _ _).mpr (hGs x).1
    have hex : ∃ y∈wordsOfLength (W.length.eval x.length),W.test x y := ⟨G x,hmem,hvalid⟩
    have hs : (leastWitness W x).isSome := by
      simpa [leastWitness,List.find?_isSome] using hex
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hvlen,hvvalid⟩ := some_valid W x v hv
    have hvg : v ≤ G x := sorted_find_min _ _ (words_sorted _) v (G x) hv hmem (by simpa using hvalid)
    have hgv : G x ≤ v := (hGs x).2.2.2 v hvlen hvvalid
    have he : v=G x := le_antisymm hvg hgv
    simpa [he] using hv
end StudentTeacher976.Adaptivity.SourceLeastWitness
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=W.length.eval x.length ∧
        ((D x).headD false=true ↔ x∈L) ∧
        leastWitness W x=(if (D x).headD false=true then some (G x) else none) := SourceLeastWitness.alignment i L W
end
