-- Prove2me | Definitions.hex_f9.hex_4d.Def_P08A_HornProjectionClassifier
-- name    : P08A_HornProjectionClassifier
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T15:39:06.25768+00:00
-- url     : https://prove2.me/theorems/f94dafa1-fb52-52b8-8050-6942941bc677
-- title:
--   Horn-CNF graph projection and Boolean conjunction coordinates
-- statement:
--   Defines finite Boolean input and output words, Horn clauses, exact existential projection of a Horn clause set, and coordinatewise constant-zero or positive-conjunction functions.
-- source:
--   P08-A research note on exact Horn-CNF existential projections of finite total Boolean-function graphs.

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

namespace P08A

def WordMeet {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => x i && y i

def WordLE {n : Nat} (x y : Fin n → Bool) : Prop :=
  ∀ i, x i = true → y i = true

def WordTop {n : Nat} : Fin n → Bool := fun _ => true

def ConjOn {n : Nat} (s : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  if ∀ i ∈ s, x i = true then true else false

def CoordinateShape {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  (∀ x, f x = false) ∨ ∃ s : Finset (Fin n), ∀ x, f x = ConjOn s x

abbrev GraphVar (n m k : Nat) := Fin n ⊕ Fin m ⊕ Fin k

structure HClause (α : Type) where
  premises : Finset α
  conclusion : Option α
  deriving DecidableEq

def ClauseSat {α : Type} (c : HClause α) (ρ : α → Bool) : Prop :=
  (∀ v ∈ c.premises, ρ v = true) →
    match c.conclusion with
    | none => False
    | some v => ρ v = true

def CNFSat {α : Type} (cs : Set (HClause α)) (ρ : α → Bool) : Prop :=
  ∀ c, c ∈ cs → ClauseSat c ρ

def Assign {n m k : Nat} (x : Fin n → Bool) (y : Fin m → Bool) (z : Fin k → Bool) :
    GraphVar n m k → Bool
  | Sum.inl i => x i
  | Sum.inr (Sum.inl j) => y j
  | Sum.inr (Sum.inr a) => z a

def PointMeet {α : Type} (x y : α → Bool) : α → Bool := fun a => x a && y a

def HornGraphRepresentable {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ k : Nat, ∃ cs : Set (HClause (GraphVar n m k)),
    ∀ x y, (f x = y ↔ ∃ z, CNFSat cs (Assign x y z))

def SpecValue {n : Nat} (s : Option (Finset (Fin n))) (x : Fin n → Bool) : Bool :=
  match s with
  | none => false
  | some t => ConjOn t x

def VectorShape {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ spec : Fin m → Option (Finset (Fin n)),
    ∀ x j, f x j = SpecValue (spec j) x

def InputVar {n m : Nat} (i : Fin n) : GraphVar n m 0 := Sum.inl i

def OutputVar {n m : Nat} (j : Fin m) : GraphVar n m 0 := Sum.inr (Sum.inl j)

def SpecClauseSet {n m : Nat}
    (spec : Fin m → Option (Finset (Fin n))) :
    Set (HClause (GraphVar n m 0)) :=
  {c | ∃ j, match spec j with
    | none => c = ⟨{OutputVar j}, none⟩
    | some t =>
        (∃ i ∈ t, c = ⟨{OutputVar j}, some (InputVar i)⟩) ∨
          c = ⟨t.image InputVar, some (OutputVar j)⟩}

def ZeroAux {n m : Nat} : Fin 0 → Bool := Fin.elim0

end P08A


