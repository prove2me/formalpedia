-- Prove2me | Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
-- name    : MoserTardosTheorem_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T05:19:08.747157+00:00
-- url     : https://prove2.me/theorems/fa29ba58-2fb3-4067-a112-a2ae0e28fe57
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardosTheorem
open Finset
section Prob
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
def IsPMF (P : ι → α → ℝ) : Prop := (∀ i a, 0 ≤ P i a) ∧ ∀ i, ∑ a, P i a = 1
def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)
def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω
open Classical in
/-- Probability of an event in the product space. -/
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)
end Prob
variable {ι α : Type*} {n : ℕ}
open Classical in
/-- The neighbours of event `j`: the other events sharing a variable with it. -/
noncomputable def nbr (vbl : Fin n → Finset ι) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun k => k ≠ j ∧ ¬ Disjoint (vbl j) (vbl k)
open Classical in
/-- The first event (in the order of `Fin n`) holding at `ω`, if any. -/
noncomputable def firstViolated (ev : Fin n → (ι → α) → Prop) (ω : ι → α) : Option (Fin n) :=
  if h : (univ.filter fun j => ev j ω).Nonempty then some ((univ.filter fun j => ev j ω).min' h)
  else none
open Classical in
/-- One step of the algorithm on a state (current assignment, next table index of each
variable): resample the variables of the first violated event from the table, if any. -/
noncomputable def step (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (T : ι → ℕ → α) (st : (ι → α) × (ι → ℕ)) : (ι → α) × (ι → ℕ) :=
  match firstViolated ev st.1 with
  | none => st
  | some j => (fun i => if i ∈ vbl j then T i (st.2 i) else st.1 i,
      fun i => if i ∈ vbl j then st.2 i + 1 else st.2 i)
noncomputable def run (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop) (T : ι → ℕ → α) :
    ℕ → (ι → α) × (ι → ℕ)
  | 0 => (fun i => T i 0, fun _ => 1)
  | t + 1 => step vbl ev T (run vbl ev T t)
noncomputable def logAt (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop) (T : ι → ℕ → α)
    (s : ℕ) : Option (Fin n) :=
  firstViolated ev (run vbl ev T s).1
open Classical in
/-- The number of resamplings of event `j` among the first `t` steps. -/
noncomputable def count (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (T : ι → ℕ → α) (j : Fin n) (t : ℕ) : ℕ :=
  ((range t).filter fun s => logAt vbl ev T s = some j).card
open Classical in
/-- The total number of resamplings among the first `t` steps. -/
noncomputable def totalCount (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (T : ι → ℕ → α) (t : ℕ) : ℕ :=
  ((range t).filter fun s => (logAt vbl ev T s).isSome).card
def tableLaw (P : ι → α → ℝ) (L : ℕ) : ι × Fin L → α → ℝ := fun e => P e.1
def extend {L : ℕ} (a₀ : α) (T : ι × Fin L → α) : ι → ℕ → α :=
  fun i k => if h : k < L then T (i, ⟨k, h⟩) else a₀
def inst (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    MoserTardos.Inst ι α n := ⟨vbl, ev, hdep⟩
variable [Fintype ι] [DecidableEq ι] [Fintype α]
end MoserTardosTheorem


