-- Prove2me | Definitions.hex_7c.hex_69.Def_P02AResult
-- name    : P02AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:54:57.514952+00:00
-- url     : https://prove2.me/theorems/7c69d915-d715-5bea-bfe9-00759a9618ac
-- title:
--   Single-bit query recovery: an XOR verifier and a full-rank exact-cover reduction — model
-- statement:
--   Recoverability means indistinguishability on the fibers of the selected observations. A witness is a subset of rows checked at each coordinate. The matrix construction explicitly appends one unit row per universe element to the incidence rows.
-- source:
--   P02, 20261206T114645Z.

module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
set_option Elab.async false

namespace OneBit
open Finset
abbrev F := ZMod 2
abbrev Input (n : ℕ) := Fin n → F
abbrev Row (n : ℕ) := Input n →ₗ[F] F
variable {n m k : ℕ} {I : Type}

def Recover (G : I → Row n) (t : Row n) (k : ℕ) :=
  ∃ S : Finset I, S.card ≤ k ∧ ∀ x y : Input n, (∀ i ∈ S, G i x = G i y) → t x = t y

def Witness (G : I → Row n) (t : Row n) (S : Finset I) :=
  ∀ j : Fin n, (∑ i ∈ S, G i (Pi.single j 1)) = t (Pi.single j 1)

abbrev Family (m k : ℕ) := Fin m → Finset (Fin (3*k))

def incid {U : Type} (R : I → Finset U) (S : Finset I) [DecidableEq U] (j : U) :=
  (S.filter fun i => j ∈ R i).card

def Exact (T : Family m k) := ∃ S : Finset (Fin m), S.card=k ∧ ∀ j, incid T S j=1

def extend (T : Family m k) : Fin m ⊕ Fin (3*k) → Finset (Fin (3*k))
  | .inl i => T i
  | .inr j => {j}

noncomputable def row (S : Finset (Fin n)) : Row n := ∑ j ∈ S, LinearMap.proj j
noncomputable def matrix (T : Family m k) := row ∘ extend T

def Characterization :=
  (∀ (I : Type) n (G : I → Row n) (t : Row n) k,
    Recover G t k ↔ ∃ S : Finset I, S.card ≤ k ∧ Witness G t S) ∧
  ∀ m k (T : Family m k), (∀ i, (T i).card=3) →
    Function.Injective (fun x => fun i => matrix T i x) ∧
    Fintype.card (Fin m ⊕ Fin (3*k)) = m+3*k ∧
    (Exact T ↔ Recover (matrix T) (row univ) k)
end OneBit


