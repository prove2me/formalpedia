-- Prove2me | Definitions.hex_8e.hex_c1.Def_P11ShiftResult
-- name    : P11ShiftResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:18:34.845002+00:00
-- url     : https://prove2.me/theorems/8ec19d37-9370-55b2-87c8-2704d25aea20
-- title:
--   Coefficient-state closure for binary Frobenius-shift circuits
-- statement:
--   A topologically numbered circuit defines formal coefficients indexed by natural exponent vectors. A shift maps exponent e to b+2e, exactly the action of the monomial times Frobenius square. Linear forms for digit transitions are built by a bounded shared table.
-- source:
--   P11, 9 December 2026, coefficient decimation, 06:32 UTC.

module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Union
@[expose] public section

set_option Elab.async false
namespace BitClosure
open Finset
abbrev F := ZMod 2
abbrev V (s : ℕ) := Fin s → F
abbrev Lane (n : ℕ) := Fin n → Fin 2
abbrev Exp (n : ℕ) := Fin n → ℕ
variable {n s : ℕ}
inductive Op (n s : ℕ)
  | constant (c : F)
  | plus (i j : Fin s)
  | shift (b : Lane n) (i : Fin s)

abbrev Dag (n s : ℕ) := Fin s → Op n s

def Topological (g : Dag n s) := ∀ j, match g j with
  | .constant _ => True
  | .plus a b => a < j ∧ b < j
  | .shift _ a => a < j

def low (e : Exp n) : Lane n := fun i => ⟨e i % 2,Nat.mod_lt _ (by decide)⟩
def high (e : Exp n) : Exp n := fun i => e i / 2
def push (b : Lane n) (e : Exp n) : Exp n := fun i => (b i).val+2*e i

/-- Formal coefficient vectors, not evaluations on the Boolean cube.
In characteristic two, x^b times a square moves a coefficient at e to b+2e. -/
def Semantics (g : Dag n s) (v : Exp n → V s) := ∀ e j, v e j = match g j with
  | .constant c => if e=0 then c else 0
  | .plus a b => v e a + v e b
  | .shift a i => if low e = a then v (high e) i else 0

def tag : Op n s → Lane n
  | .shift a _ => a
  | _ => 0
def labels (g : Dag n s) := insert 0 (univ.image (fun i => tag (g i)))

noncomputable section
/-- Finite dynamic programming table: one linear form per gate and bit label
at each round, reusing the entire preceding row. -/
def row (g : Dag n s) (b : Lane n) : ℕ → Fin s → (V s →ₗ[F] F)
  | 0,_ => 0
  | t+1,j => match g j with
    | .constant _ => if b=0 then LinearMap.proj j else 0
    | .plus u v => row g b t u + row g b t v
    | .shift a i => if b=a then LinearMap.proj i else 0

def T (g : Dag n s) (b : Lane n) : V s →ₗ[F] V s := LinearMap.pi (row g b s)

def next (g : Dag n s) (U : Submodule F (V s)) := U ⊔
  Submodule.span F {v | ∃ b ∈ labels g, ∃ x ∈ U, T g b x = v}

def level (g : Dag n s) (v : V s) : ℕ → Submodule F (V s)
  | 0 => Submodule.span F {v}
  | t+1 => next g (level g v t)

def Criterion : Prop := ∀ n s (g : Dag n s) (v : Exp n → V s), Topological g → Semantics g v →
    (labels g).card ≤ s+1 ∧
    (∀ b e, T g b (v e) = v (push b e)) ∧
    (∀ b ∉ labels g, T g b = 0) ∧
    level g (v 0) s = Submodule.span F (Set.range v) ∧
    (∀ j, (∀ e, v e j=0) ↔ (∀ y ∈ level g (v 0) s, y j=0))
end
end BitClosure


