-- Prove2me | solution 1 for EvasivePatterns.queryComplexity_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:59.353996+00:00
-- url     : https://prove2.me/submissions/b253b72d-0197-45c1-9155-c6ba05c7a84f

import Mathlib.Data.List.OfFn
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Basic
import Definitions.hex_d1.hex_bc.Def_EvasivePatterns_queryComplexity
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
namespace MaxA3bEvasive
open QAlgorithms EvasivePatterns

def readTree {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) :
    List ι → (ι → Bool) → DecisionTree ι Bool Bool
  | [], a => .leaf (f a)
  | i :: is, a => .node i (fun b => readTree f is (Function.update a i b))

theorem readTree_eval {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (is : List ι) (a x : ι → Bool) :
    (readTree f is a).eval x = f (fun i => if i ∈ is then x i else a i) := by
  induction is generalizing a with
  | nil => simp [readTree, DecisionTree.eval]
  | cons i is ih =>
      simp only [readTree, DecisionTree.eval, ih]
      congr 1
      funext j
      by_cases hj : j = i <;> by_cases hm : j ∈ is <;>
        simp [hj, hm, Function.update_apply]

theorem readTree_queries {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (is : List ι) (a x : ι → Bool) : (readTree f is a).queries x ≤ is.length := by
  induction is generalizing a with
  | nil => simp [readTree, DecisionTree.queries]
  | cons i is ih =>
      simpa only [readTree, DecisionTree.queries, List.length_cons, Nat.add_comm 1] using
        Nat.succ_le_succ (ih (Function.update a i (x i)))

theorem admissible_nonempty (P : List Bool) (n : ℕ) :
    {d : ℕ | ∃ T : DecisionTree (Fin n) Bool Bool,
      (∀ X : Fin n → Bool, T.eval X = decide (occurs P X)) ∧ T.MakesAtMost d}.Nonempty := by
  let f : (Fin n → Bool) → Bool := fun X => decide (occurs P X)
  refine ⟨n, readTree f (List.finRange n) (fun _ => false), ?_, ?_⟩
  · intro X
    simpa using readTree_eval f (List.finRange n) (fun _ => false) X
  · intro X
    simpa using readTree_queries f (List.finRange n) (fun _ => false) X

def padded {n : ℕ} (X : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) : Bool :=
  if h : i.val < n then X ⟨i.val, h⟩ else b

theorem padded_list {n : ℕ} (X : Fin n → Bool) (b : Bool) :
    List.ofFn (padded X b) = List.ofFn X ++ [b] := by
  rw [List.ofFn_succ_last]
  have hf : (fun i : Fin n => padded X b i.castSucc) = X := by
    funext i
    simp [padded, i.isLt]
  rw [hf]
  simp [padded]

theorem infix_padding (P L : List Bool) :
    (P <:+: L ++ [!(P.getLastD false)]) ↔ P <:+: L := by
  constructor
  · intro h
    rcases List.infix_concat_iff.mp h with hs | hi
    · rcases List.suffix_concat_iff.mp hs with hz | ⟨t, ht, _⟩
      · simp [hz]
      · have he := congrArg (fun Q : List Bool => Q.getLastD false) ht
        have bad : P.getLastD false = !(P.getLastD false) := by simpa using he
        cases hlast : P.getLastD false <;> simp [hlast] at bad
    · exact hi
  · intro h
    exact List.infix_append_of_infix_left h

theorem occurs_padding (P : List Bool) {n : ℕ} (X : Fin n → Bool) :
    occurs P (padded X (!(P.getLastD false))) ↔ occurs P X := by
  change (P <:+: List.ofFn _) ↔ P <:+: List.ofFn X
  rw [padded_list]
  exact infix_padding P (List.ofFn X)

def clipTree {n : ℕ} (b : Bool) :
    DecisionTree (Fin (n + 1)) Bool Bool → DecisionTree (Fin n) Bool Bool
  | .leaf a => .leaf a
  | .node i next =>
      if h : i.val < n then
        .node ⟨i.val, h⟩ (fun a => clipTree b (next a))
      else clipTree b (next b)

theorem clipTree_eval {n : ℕ} (b : Bool) (T : DecisionTree (Fin (n + 1)) Bool Bool)
    (X : Fin n → Bool) : (clipTree b T).eval X = T.eval (padded X b) := by
  induction T with
  | leaf a => rfl
  | node i next ih =>
      by_cases h : i.val < n
      · simp [clipTree, DecisionTree.eval, padded, h, ih]
      · simp [clipTree, DecisionTree.eval, padded, h, ih]

theorem clipTree_queries {n : ℕ} (b : Bool) (T : DecisionTree (Fin (n + 1)) Bool Bool)
    (X : Fin n → Bool) : (clipTree b T).queries X ≤ T.queries (padded X b) := by
  induction T with
  | leaf a => simp [clipTree, DecisionTree.queries]
  | node i next ih =>
      by_cases h : i.val < n
      · simp only [clipTree, h, dite_true, DecisionTree.queries, padded]
        simpa only [h, dite_true] using Nat.add_le_add_left (ih (X ⟨i.val, h⟩)) 1
      · simp only [clipTree, h, dite_false, DecisionTree.queries, padded]
        have hh := ih b
        omega

end MaxA3bEvasive

open EvasivePatterns QAlgorithms

theorem solution (P : List Bool) : Monotone (queryComplexity P) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨T, hT, hd⟩ := Nat.sInf_mem (MaxA3bEvasive.admissible_nonempty P (n + 1))
  change sInf _ ≤ sInf _
  apply Nat.sInf_le
  refine ⟨MaxA3bEvasive.clipTree (!(P.getLastD false)) T, ?_, ?_⟩
  · intro X
    simp only [MaxA3bEvasive.clipTree_eval, hT, MaxA3bEvasive.occurs_padding]
  · intro X
    exact (MaxA3bEvasive.clipTree_queries _ T X).trans (hd _)
