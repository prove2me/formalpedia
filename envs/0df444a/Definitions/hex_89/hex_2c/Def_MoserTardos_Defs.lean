-- Prove2me | Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
-- name    : MoserTardos_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:53:38.01736+00:00
-- url     : https://prove2.me/theorems/892cdc70-4474-5ac1-b49c-f863cf6b490e
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Defs.lean

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset Pseudorandom
open Classical in
/-- An instance of the variable setting: `n` events on assignments `ι → α`, event `j` determined
by the variables in `vbl j`. -/
structure Inst (ι α : Type*) (n : ℕ) where
  /-- The variables of each event. -/
  vbl : Fin n → Finset ι
  /-- The events. -/
  ev : Fin n → (ι → α) → Prop
  /-- Each event is determined by its variables. -/
  dep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')
namespace Inst
variable {ι α : Type*} {n : ℕ} (I : Inst ι α n)
open Classical in
/-- The neighbours of event `j`: the other events sharing a variable with it. -/
noncomputable def nbr (j : Fin n) : Finset (Fin n) :=
  univ.filter fun k => k ≠ j ∧ ¬ Disjoint (I.vbl j) (I.vbl k)
noncomputable def nbrIncl [DecidableEq ι] (j : Fin n) : Finset (Fin n) := insert j (I.nbr j)
structure State (ι α : Type*) where
  /-- The current assignment. -/
  val : ι → α
  /-- The next table index of each variable. -/
  cnt : ι → ℕ
open Classical in
/-- The first event (in the order of `Fin n`) holding at `ω`, if any. -/
noncomputable def firstViolated (ω : ι → α) : Option (Fin n) :=
  if h : (univ.filter fun j => I.ev j ω).Nonempty then some ((univ.filter fun j => I.ev j ω).min' h)
  else none
open Classical in
/-- Resample the variables of event `j` from the table `T`. -/
noncomputable def resample (T : ι → ℕ → α) (j : Fin n) (st : State ι α) : State ι α where
  val i := if i ∈ I.vbl j then T i (st.cnt i) else st.val i
  cnt i := if i ∈ I.vbl j then st.cnt i + 1 else st.cnt i
noncomputable def step (T : ι → ℕ → α) (st : State ι α) : State ι α :=
  match I.firstViolated st.val with
  | none => st
  | some j => I.resample T j st
def init (T : ι → ℕ → α) : State ι α where
  val i := T i 0
  cnt _ := 1
noncomputable def run (T : ι → ℕ → α) : ℕ → State ι α
  | 0 => init T
  | t + 1 => I.step T (run T t)
noncomputable def logAt (T : ι → ℕ → α) (s : ℕ) : Option (Fin n) := I.firstViolated (I.run T s).val
open Classical in
/-- The number of resamplings of event `j` among the first `t` steps. -/
noncomputable def count (T : ι → ℕ → α) (j : Fin n) (t : ℕ) : ℕ :=
  ((range t).filter fun s => I.logAt T s = some j).card
open Classical in
/-- The total number of resamplings among the first `t` steps. -/
noncomputable def totalCount (T : ι → ℕ → α) (t : ℕ) : ℕ :=
  ((range t).filter fun s => (I.logAt T s).isSome).card
end Inst
def tableLaw {ι α : Type*} (P : ι → α → ℝ) (L : ℕ) : ι × Fin L → α → ℝ := fun e => P e.1
def extend {ι α : Type*} {L : ℕ} (a₀ : α) (T : ι × Fin L → α) : ι → ℕ → α :=
  fun i k => if h : k < L then T (i, ⟨k, h⟩) else a₀
end MoserTardos


