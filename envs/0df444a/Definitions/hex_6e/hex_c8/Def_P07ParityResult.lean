-- Prove2me | Definitions.hex_6e.hex_c8.Def_P07ParityResult
-- name    : P07ParityResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:49:58.869234+00:00
-- url     : https://prove2.me/theorems/6ec81699-2ff3-5b3a-8a91-0ab641720411
-- title:
--   Auxiliary-variable lower bound for existential 3-CNF representations of even-arity parity — model
-- statement:
--   An effective clause forbids one pattern on at most three distinct coordinates, split between the input and auxiliary strings. A CNF is a collection of such clauses. A string satisfies the represented relation if there is a satisfying setting of the auxiliary string. Duplicate literals collapse and tautological clauses may be omitted.
-- source:
--   P07, 20261209T232030Z.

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
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
set_option Elab.async false

namespace AuxBits
open Finset Classical
abbrev F := ZMod 2
abbrev X (n : ℕ) := Fin n → F
variable {n k : ℕ}

/-- A non-tautological clause is specified by its single forbidden pattern on
its distinct original and auxiliary coordinates. Unused bits of the pattern
are irrelevant. This allows clauses shorter than three and repeated literals. -/
structure Clause (n k : ℕ) where
  inputs : Finset (Fin n)
  aux : Finset (Fin k)
  x : X n
  a : X k
  width : inputs.card + aux.card ≤ 3
abbrev CNF (n k : ℕ) := Set (Clause n k)

def active (c : Clause n k) (a : X k) := ∀ i∈c.aux, a i=c.a i
def avoids (c : Clause n k) (x : X n) := ¬ ∀ i∈c.inputs, x i=c.x i

def sat (G : CNF n k) (a : X k) (x : X n) := ∀ c ∈ G, active c a → avoids c x

def odd (x : X n) := (∑ i, x i)=1
def represents (G : CNF n k) := ∀ x, (∃ a, sat G a x) ↔ odd x

def LowerBound := ∀ h k, 3≤h → ∀ G : CNF (2*h) k, represents G → h≤k
end AuxBits


