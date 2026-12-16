-- Prove2me | Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
-- name    : QSampVerif_E261ClockStackGrowth
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:44:46.277283+00:00
-- url     : https://prove2.me/theorems/6dac2e47-897b-586a-8fe8-d583cac665dc
-- title:
--   Iteration and stack-growth bounds for stack Turing machines
-- statement:
--   This bundle provides the total stack length and bounds on how much a stack Turing machine can grow its stacks. The function `pushCount` counts the maximal number of pushes along one execution path through a machine statement. The quantity `pushMax` is its maximum over the finite set of machine labels. If a configuration reaches another after $t$ steps, the total length of the final stacks is at most the initial total length plus $t$ times `pushMax`. The bundle also provides the lifted statement that embeds labels, adds an auxiliary clock stack, and exits through a fixed label when the clock runs out. Iteration formulas handle the empty and nonempty input cases.
--
--   These supporting declarations are from Nickrobbins95's accepted proof of the clocked polynomial-time simulation theorem. The classical verification proof uses the stack-growth estimate to bound the verifier's encoded state.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Thm_QAlgorithms_DeWolf_clocked_tm2_polytime.lean#L23-L424; from Nickrobbins95’s accepted Prove2Me proof https://prove2.me/submissions/abe2c10a-a848-4708-ade7-19a1321ac161

-- Prove2me | solution 1 for QAlgorithms.DeWolf.clocked_tm2_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-13T19:39:55.590686+00:00
-- url     : https://prove2.me/submissions/abe2c10a-a848-4708-ade7-19a1321ac161

-- Source snapshot: prove2me/formalpedia@22c157a4124cae346929f3f8ef86a31c3c0e63f2 (Apache-2.0).
-- This file retains the reusable operator and stack-growth facts from the source.
-- The source already publishes `QAlgorithms.DeWolf.clocked_tm2_polytime`.
-- License: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).

import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace E261Clock

open Turing

lemma iter_none {α : Type} (f : α → Option α) : ∀ n, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f n

lemma iter_some {α : Type} (f : α → Option α) (n : ℕ) (a : α) :
    (flip bind f)^[n + 1] (some a) = (flip bind f)^[n] (f a) := by
  rw [Function.iterate_succ_apply]; rfl

section Lift

variable {K A : Type} [DecidableEq K] [DecidableEq A] {Γ : K → Type} {G : Type} {Λ Λ' σ : Type}

/-- alphabets with extra aux stacks `A`, each with alphabet `G` -/
abbrev XΓ (Γ : K → Type) (G : Type) (j : K ⊕ A) : Type :=
  Sum.casesOn (motive := fun _ => Type) j Γ (fun _ => G)

/-- the lifted statement; `e` embeds labels, `X` is the exit label, `a0` the clock -/
def liftS (e : Λ → Λ') (X : Λ') (a0 : A) : TM2.Stmt Γ Λ σ → TM2.Stmt (XΓ (A := A) Γ G) Λ' (σ × Option G)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftS e X a0 q)
  | .peek k f q => .peek (.inl k) (fun s v => (f s.1 v, s.2)) (liftS e X a0 q)
  | .pop k f q => .pop (.inl k) (fun s v => (f s.1 v, s.2)) (liftS e X a0 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftS e X a0 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftS e X a0 q₁) (liftS e X a0 q₂)
  | .goto f => .pop (.inr a0) (fun s v => (s.1, v))
      (.branch (fun s => s.2.isSome) (.goto fun s => e (f s.1)) (.goto fun _ => X))
  | .halt => .goto fun _ => X

end Lift

section Drain

variable {J : Type} [DecidableEq J] {Γ' : J → Type} {Λ' σ H : Type}

/-- total stack length -/
def tot [Fintype J] (S : ∀ j, List (Γ' j)) : ℕ := ∑ j, (S j).length

end Drain

section Growth

variable {J : Type} [DecidableEq J] {Γ' : J → Type} {Λ σ : Type}

/-- maximal number of pushes along any path of a statement -/
def pushCount : TM2.Stmt Γ' Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

lemma tot_update [Fintype J] (S : ∀ j, List (Γ' j)) (j0 : J) (L : List (Γ' j0)) :
    tot (Function.update S j0 L) + (S j0).length = tot S + L.length := by
  unfold tot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  simp only [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase j0, (Function.update S j0 L j).length =
      ∑ j ∈ Finset.univ.erase j0, (S j).length :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [this]; ring

lemma tot_stepAux [Fintype J] (q : TM2.Stmt Γ' Λ σ) :
    ∀ (s : σ) (S : ∀ j, List (Γ' j)), tot (TM2.stepAux q s S).stk ≤ tot S + pushCount q := by
  induction q with
  | push k f q ih =>
    intro s S
    simp only [TM2.stepAux, pushCount]
    have h1 := tot_update S k (f s :: S k)
    have h2 := ih s (Function.update S k (f s :: S k))
    simp only [List.length_cons] at h1
    omega
  | peek k f q ih =>
    intro s S
    simp only [TM2.stepAux, pushCount]
    exact ih _ S
  | pop k f q ih =>
    intro s S
    simp only [TM2.stepAux, pushCount]
    have h1 := tot_update S k (S k).tail
    have h2 := ih (f s (S k).head?) (Function.update S k (S k).tail)
    have h3 : (S k).tail.length ≤ (S k).length := by simp
    omega
  | load a q ih =>
    intro s S
    simp only [TM2.stepAux, pushCount]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro s S
    simp only [TM2.stepAux, pushCount]
    cases f s
    · exact (ih₂ s S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ s S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    intro s S
    simp [TM2.stepAux]
  | halt =>
    intro s S
    simp [TM2.stepAux]

/-- per-step push bound of a machine -/
def pushMax [Fintype Λ] (M : Λ → TM2.Stmt Γ' Λ σ) : ℕ := Finset.univ.sup fun l => pushCount (M l)

theorem tot_iter [Fintype J] [Fintype Λ] (M : Λ → TM2.Stmt Γ' Λ σ) :
    ∀ (n : ℕ) (c c' : TM2.Cfg Γ' Λ σ), (flip bind (TM2.step M))^[n] (some c) = some c' →
      tot c'.stk ≤ tot c.stk + n * pushMax M := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c c' h
    obtain ⟨l, s, S⟩ := c
    rw [iter_some] at h
    cases l with
    | none =>
      rw [show TM2.step M ⟨none, s, S⟩ = none from rfl, iter_none] at h
      exact absurd h (by simp)
    | some l =>
      have h1 := ih _ c' h
      have h2 := tot_stepAux (M l) s S
      have h3 : pushCount (M l) ≤ pushMax M := Finset.le_sup (f := fun l => pushCount (M l)) (Finset.mem_univ l)
      rw [add_mul, one_mul]
      simp only at h1 h2 ⊢
      omega

end Growth

end E261Clock


