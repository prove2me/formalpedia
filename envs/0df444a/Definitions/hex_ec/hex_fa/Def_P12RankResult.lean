-- Prove2me | Definitions.hex_ec.hex_fa.Def_P12RankResult
-- name    : P12RankResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:22:54.627554+00:00
-- url     : https://prove2.me/theorems/ecfaf367-b657-5209-b3ed-1ca976d46cc5
-- title:
--   Rank-parameterized AND-input cover search and exact circuit counting — model
-- statement:
--   Primary inputs and all gate outputs form a trace. The circuit forms have constants and linear parts; the cover rank uses only the latter. Topological dependence ensures unique accepting traces. The affine matrices and offsets are explicit for every assignment to a basis of a successful space. The independent graph reduction keeps every edge gate in the output XOR.
-- source:
--   P12, 20261206T001245Z.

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
@[expose] public section
set_option Elab.async false

namespace RankCover
open Module Finset
noncomputable section
open Classical
abbrev F := ZMod 2
abbrev Trace (n g : ℕ) := (Fin n ⊕ Fin g) → F
abbrev Row (n g : ℕ) := Trace n g →ₗ[F] F
abbrev Space (n g : ℕ) := Submodule F (Row n g)
variable {n g : ℕ}
structure Form (n g : ℕ) where
  row : Row n g
  off : F

def value (p : Form n g) (z : Trace n g) := p.row z + p.off
def input (z : Trace n g) := fun i => z (.inl i)

/-- XOR, complements, and constants have been absorbed into affine forms.
Each AND reads only primary inputs and earlier AND outputs. -/
structure Network (n g : ℕ) where
  l : Fin g → Form n g
  r : Fin g → Form n g
  out : Form n g
  before : ∀ i (x y : Trace n g), input x = input y →
    (∀ j < i, x (.inr j) = y (.inr j)) →
    value (l i) x = value (l i) y ∧ value (r i) x = value (r i) y

def accepts (D : Network n g) (z : Trace n g) :=
  (∀ i, z (.inr i) = value (D.l i) z * value (D.r i) z) ∧ value D.out z=1

def count (D : Network n g) := Nat.card {x : Fin n → F // ∃ z, input z=x ∧ accepts D z}

def covers (D : Network n g) (U : Space n g) :=
  ∀ i, (D.l i).row ∈ U ∨ (D.r i).row ∈ U

def add (U : Space n g) (f : Row n g) := U ⊔ Submodule.span F {f}
def bad (D : Network n g) (U : Space n g) (i : Fin g) := (D.l i).row ∉ U ∧ (D.r i).row ∉ U

/-- Branch on an arbitrary uncovered gate; no covering set is required as input. -/
def search (D : Network n g) : ℕ → Space n g → List (Space n g)
  | 0,U => if covers D U then [U] else []
  | h+1,U => if w : ∃ i, bad D U i then
    search D h (add U (D.l w.choose).row) ++ search D h (add U (D.r w.choose).row)
    else [U]

def tag (U : Space n g) (z : Trace n g) : Fin (finrank F U) → F :=
  fun i => (finBasis F U i).val z

def observed (U : Space n g) (u : Fin (finrank F U) → F) (p : Form n g) (h : p.row ∈ U) :=
  (finBasis F U).constr F u (⟨p.row,h⟩ : U) + p.off

def scale (b : F) (p : Form n g) : Form n g := ⟨b • p.row,b*p.off⟩

def gate (D : Network n g) (U : Space n g) (u : Fin (finrank F U) → F) (i : Fin g) : Form n g :=
  if h : (D.l i).row ∈ U then scale (observed U u (D.l i) h) (D.r i)
  else if h : (D.r i).row ∈ U then scale (observed U u (D.r i) h) (D.l i)
  else ⟨0,0⟩

/-- One matrix for a basis assignment, one row for every basis value, AND and final acceptance. -/
abbrev EqIdx {n g : ℕ} (U : Space n g) := Fin (finrank F U) ⊕ (Fin g ⊕ Unit)

def matrixOf (D : Network n g) (U : Space n g) (u : Fin (finrank F U) → F) :
    Trace n g →ₗ[F] (EqIdx U → F) := LinearMap.pi fun j => match j with
  | .inl k => (finBasis F U k).val
  | .inr (.inl i) => (LinearMap.proj (.inr i) : Row n g) - (gate D U u i).row
  | .inr (.inr _) => D.out.row

def rhs (D : Network n g) (U : Space n g) (u : Fin (finrank F U) → F) : EqIdx U → F
  | .inl k => u k
  | .inr (.inl i) => (gate D U u i).off
  | .inr (.inr _) => 1-D.out.off

def byRank (D : Network n g) (U : Space n g) :=
  ∑ u : Fin (finrank F U) → F, if rhs D U u ∈ (matrixOf D U u).range then
    2^finrank F (matrixOf D U u).ker else (0:ℕ)

def visits : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + 2 * visits k

def proj (g) (i : Fin n) : Row n g := LinearMap.proj (.inl i)
def coordinate (l r : Fin g → Fin n) : Network n g :=
  ⟨fun i => ⟨proj g (l i),0⟩, fun i => ⟨proj g (r i),0⟩,⟨∑ j : Fin g, (LinearMap.proj (.inr j) : Row n g),0⟩,
    fun i _ _ e _ => ⟨congrArg (· + (0:F)) (congrFun e (l i)),congrArg (· + (0:F)) (congrFun e (r i))⟩⟩

def Result := ∀ n g,
  (∀ (D : Network n g) h,
    ((search D h ⊥).length ≤ 2^h ∧ visits h = 2^(h+1)-1 ∧ (∑ j ∈ range (h+1), visits j) < 2^(h+2)) ∧
    ((search D h ⊥) ≠ [] ↔ ∃ U, covers D U ∧ finrank F U ≤ h) ∧
    ∀ U ∈ search D h ⊥, covers D U ∧ finrank F U ≤ h ∧
      Fintype.card (Fin (finrank F U) → F) = 2^finrank F U ∧ count D = byRank D U) ∧
  (∀ (l r : Fin g → Fin n) h,
    (∃ U, covers (coordinate l r) U ∧ finrank F U ≤ h) ↔
    ∃ S : Finset (Fin n), S.card ≤ h ∧ ∀ i, l i ∈ S ∨ r i ∈ S)
end
end RankCover


