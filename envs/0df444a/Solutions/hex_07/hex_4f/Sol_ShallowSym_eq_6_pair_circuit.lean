-- Prove2me | solution 1 for ShallowSym.eq_6_pair_circuit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:26:00.140935+00:00
-- url     : https://prove2.me/submissions/a707fb15-3296-43e9-beb2-91ad03535f0f

import Mathlib
import Definitions.hex_93.hex_ed.Def_ShallowSym_IsSymmetric
import Definitions.hex_61.hex_55.Def_ShallowSym_Layer
import Definitions.hex_98.hex_99.Def_ShallowSym_pairFn

set_option autoImplicit false

namespace SS6
open ShallowSym

/-- substitute literals -/
def rename {r n : ℕ} (f : Fin r × Bool → Fin n × Bool) : (m : ℕ) → Layer r m → Layer n m
  | 0, ℓ => f (show Fin r × Bool from ℓ)
  | m + 1, cs => (show List (Layer r m) from cs).map (rename f m)

theorem eval_rename {r n : ℕ} (f : Fin r × Bool → Fin n × Bool) (x : Cube n) (y : Cube r)
    (hf : ∀ ℓ : Fin r × Bool, (x (f ℓ).1 == (f ℓ).2) = (y ℓ.1 == ℓ.2)) :
    ∀ (m : ℕ) (b : Bool) (φ : Layer r m), eval m b (rename f m φ) x = eval m b φ y := by
  intro m
  induction m with
  | zero => intro b φ; simp only [eval, rename]; exact hf _
  | succ m ih =>
    intro b φ
    change List (Layer r m) at φ
    cases b
    · simp only [eval, rename]
      induction φ with
      | nil => rfl
      | cons c cs ihc => simp only [List.map_cons, List.all_cons, ih, ihc]
    · simp only [eval, rename]
      induction φ with
      | nil => rfl
      | cons c cs ihc => simp only [List.map_cons, List.any_cons, ih, ihc]

theorem size_rename {r n : ℕ} (f : Fin r × Bool → Fin n × Bool) :
    ∀ (m : ℕ) (φ : Layer r m), size m (rename f m φ) = size m φ := by
  intro m
  induction m with
  | zero => intro φ; rfl
  | succ m ih =>
    intro φ
    change List (Layer r m) at φ
    simp only [size, rename]
    congr 1
    induction φ with
    | nil => rfl
    | cons c cs ihc => simp only [List.map_cons, List.sum_cons, ih, ihc]

end SS6

open ShallowSym in
theorem solution (m : ℕ) (hm : 2 ≤ m) (S : ℕ → ℕ)
    (hS : ∀ (r : ℕ) (g : Cube r → Bool), IsSymmetric g →
      ∃ ψ : Layer r m, (∀ y, evalPi m ψ y = g y) ∧ size m ψ ≤ S r)
    {n k : ℕ} (β : Fin n → Fin k) (s : Fin k → ZMod k) (i j : Fin k) (hij : i ≠ j) :
    ∃ ψ : Layer n m, (∀ x, evalPi m ψ x = pairFn β s i j x) ∧
      size m ψ ≤ S ((Finset.univ.filter (fun a => β a = i)).card +
        (Finset.univ.filter (fun a => β a = j)).card) := by
  classical
  set T := {a // β a = i} ⊕ {a // β a = j} with hT
  set Bi := (Finset.univ.filter (fun a => β a = i)).card
  set Bj := (Finset.univ.filter (fun a => β a = j)).card
  have hcardT : Fintype.card T = Bi + Bj := by
    simp only [hT, Fintype.card_sum, Fintype.card_subtype, Bi, Bj]
  let E : T ≃ Fin (Bi + Bj) := (Fintype.equivFin T).trans (finCongr hcardT)
  let emb : T → Fin n := fun t => Sum.elim (fun a => a.1) (fun a => a.1) t
  let pol : T → Bool := fun t => Sum.elim (fun _ => true) (fun _ => false) t
  let Y : Cube n → Cube (Bi + Bj) := fun x a => (x (emb (E.symm a)) == pol (E.symm a))
  let g : Cube (Bi + Bj) → Bool :=
    fun y => decide (((weight y : ℕ) : ZMod k) ≠ ((Bj : ℕ) : ZMod k) + s j - s i)
  have hg : IsSymmetric g := by
    intro y y' h; simp only [g, h]
  obtain ⟨ψ, hψ, hsize⟩ := hS (Bi + Bj) g hg
  let f : Fin (Bi + Bj) × Bool → Fin n × Bool :=
    fun ℓ => (emb (E.symm ℓ.1), ℓ.2 == pol (E.symm ℓ.1))
  refine ⟨SS6.rename f m ψ, ?_, ?_⟩
  · intro x
    have hev : evalPi m (SS6.rename f m ψ) x = evalPi m ψ (Y x) := by
      unfold evalPi
      apply SS6.eval_rename
      intro ℓ
      simp only [f, Y]
      cases x (emb (E.symm ℓ.1)) <;> cases ℓ.2 <;> cases pol (E.symm ℓ.1) <;> rfl
    rw [hev, hψ]
    -- weight computation
    have hw : weight (Y x) + blockWeight β x j = blockWeight β x i + Bj := by
      have h1 : weight (Y x) = (Finset.univ.filter (fun t : T => (x (emb t) == pol t) = true)).card := by
        unfold weight
        rw [← Finset.card_map E.symm.toEmbedding]
        congr 1; ext t
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Y]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro ht; exact ⟨E t, by simpa using ht, by simp⟩
      have h2 : (Finset.univ.filter (fun t : T => (x (emb t) == pol t) = true)).card =
          (Finset.univ.filter (fun a : {a // β a = i} => x a.1 = true)).card +
          (Finset.univ.filter (fun a : {a // β a = j} => x a.1 = false)).card := by
        rw [← Finset.card_disjSum]
        congr 1; ext t
        rcases t with a | a
        · simp only [emb, pol, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl]
          erw [Finset.inl_mem_disjSum]; simp
        · simp only [emb, pol, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr]
          erw [Finset.inr_mem_disjSum]; simp
      have h3 : (Finset.univ.filter (fun a : {a // β a = i} => x a.1 = true)).card =
          blockWeight β x i := by
        unfold blockWeight
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        congr 1; ext a; simp [Finset.mem_map, and_comm]
      have h4 : (Finset.univ.filter (fun a : {a // β a = j} => x a.1 = false)).card +
          blockWeight β x j = Bj := by
        unfold blockWeight
        have : (Finset.univ.filter (fun a : {a // β a = j} => x a.1 = false)).card =
            (Finset.univ.filter (fun a => β a = j ∧ x a = false)).card := by
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          congr 1; ext a; simp [Finset.mem_map, and_comm]
        rw [this, ← Finset.card_union_of_disjoint]
        · simp only [Bj]; congr 1; ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x a <;> simp
        · rw [Finset.disjoint_filter]; intro a _ h1 h2; simp_all
      omega
    have hwz : ((weight (Y x) : ℕ) : ZMod k) =
        ((blockWeight β x i : ℕ) : ZMod k) + ((Bj : ℕ) : ZMod k) - ((blockWeight β x j : ℕ) : ZMod k) := by
      have := congrArg (fun z : ℕ => (z : ZMod k)) hw
      simp only [Nat.cast_add] at this
      linear_combination this
    simp only [g, pairFn, hwz]
    congr 1
    apply propext
    apply not_congr
    constructor <;> intro h <;> linear_combination h
  · rw [SS6.size_rename]; exact hsize
