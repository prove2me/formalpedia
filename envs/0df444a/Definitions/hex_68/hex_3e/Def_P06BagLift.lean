-- Prove2me | Definitions.hex_68.hex_3e.Def_P06BagLift
-- name    : P06BagLift
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:14:32.116597+00:00
-- url     : https://prove2.me/theorems/683e8e84-b848-5257-af6a-e1739dd417bc
-- title:
--   Nice bag decompositions for products of arithmetic circuits
-- statement:
--   A leaf stores a source DAG, private variables, boundary and degree bound. Joining refers to restrictions of the same bag state. A forget node takes ownership of a variable once; previously forgotten and private variables must be disjoint across joined subtrees. Only the input factors need to be multilinear on private variables at fixed boundaries.
-- source:
--   P06 bounded-width bag interpolation, 12 December 2026 at 17:19 UTC; direct forget-node divided differences.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace P06BagLift
open MvPolynomial
abbrev P (V : Type) := MvPolynomial V (ZMod 2)
variable {V : Type} {n : ℕ}

/-- Mixed value, changed value, and one formal divided difference. -/
structure Jet (V : Type) where
  val : P V
  alt : P V
  dif : P V

def combine (x y : Jet V) : Jet V :=
  ⟨x.val*y.val,x.alt*y.alt,x.dif*y.val+x.alt*y.dif⟩

inductive Gate (V : Type) (n : ℕ) where
  | var : V → Gate V n
  | lit : ZMod 2 → Gate V n
  | add : Fin n → Fin n → Gate V n
  | mul : Fin n → Fin n → Gate V n
inductive Tape (V : Type) : ℕ → Type where
  | empty : Tape V 0
  | push {n : ℕ} : Tape V n → Gate V n → Tape V (n+1)

def act (f : V → Jet V) (h : Fin n → Jet V) : Gate V n → Jet V
  | .var x => f x
  | .lit a => ⟨C a,C a,0⟩
  | .add i j => ⟨(h i).val+(h j).val,(h i).alt+(h j).alt,(h i).dif+(h j).dif⟩
  | .mul i j => combine (h i) (h j)

def walk (f : V → Jet V) : {r : ℕ} → Tape V r → Fin r → Jet V
  | _, .empty => Fin.elim0
  | _, .push d g => let h := walk f d; Fin.cons (act f h g) h

structure Factor (V : Type) where
  n : ℕ
  tape : Tape V n
  out : Fin n
  boundary : Finset V
  free : Finset V
  degree : ℕ

/-- Nice decomposition. A join uses the union bag and looks up the two
    restrictions. Forget is the single owner of the variable's selector. -/
inductive Tree (V : Type) where
  | leaf : Factor V → Tree V
  | join : Tree V → Tree V → Tree V
  | forget : V → Tree V → Tree V

namespace Tree
variable [DecidableEq V]

def bag : Tree V → Finset V
  | .leaf f => f.boundary
  | .join a b => a.bag ∪ b.bag
  | .forget x a => a.bag.erase x

def inside : Tree V → Finset V
  | .leaf f => f.free
  | .join a b => a.inside ∪ b.inside
  | .forget x a => insert x a.inside

def D : Tree V → ℕ
  | .leaf f => f.degree
  | .join a b => a.D + b.D
  | .forget _ a => a.D

def K : Tree V → ℕ
  | .leaf _ => 0
  | .join a b => a.K + b.K
  | .forget _ a => a.K + 1

def raw (f : V → Jet V) : Tree V → Jet V
  | .leaf c => walk f c.tape c.out
  | .join a b => combine (a.raw f) (b.raw f)
  | .forget _ a => a.raw f

def constJet (p : P V) : Jet V := ⟨p,p,0⟩
def valAt (t : Tree V) (f : V → P V) : P V := (t.raw (fun i => constJet (f i))).val

def bit (b : Bool) : P V := if b then 1 else 0

def env (t : Tree V) (σ : V → Bool) (i : V) : P V :=
  if i ∈ t.bag then bit (σ i) else X i

def original (t : Tree V) (σ : V → Bool) : P V := t.valAt (t.env σ)

def Multi (S : Finset V) (p : P V) := ∀ i, p.degreeOf i ≤ if i ∈ S then 1 else 0

/-- Only the local factors need semantic degree bounds: an upper bound
    from their syntactic degrees suffices. The locality test is at the
    factor itself, not an assumption on the result of a contraction. -/
def Valid : Tree V → Prop
  | .leaf c => Disjoint c.free c.boundary ∧
    (∀ f g, (∀ i ∈ c.free ∪ c.boundary, f i = g i) → (leaf c).valAt f = (leaf c).valAt g) ∧
    ∀ σ, Multi c.free ((leaf c).original σ) ∧
      ∀ f : V → P V, (∀ i, (f i).totalDegree ≤ 1) → ((leaf c).valAt f).totalDegree ≤ c.degree
  | .join a b => a.Valid ∧ b.Valid ∧ Disjoint a.inside b.inside ∧
      Disjoint a.inside b.bag ∧ Disjoint b.inside a.bag
  | .forget x a => a.Valid ∧ x ∈ a.bag ∧ x ∉ a.inside

def boolEq (x : V) : P V := X x * X x + X x

def delta (a : Tree V) (σ : V → Bool) (x : V) (b : Bool) : P V :=
  (a.raw fun i => if i=x then ⟨X x,bit b,1⟩ else constJet (a.env σ i)).dif

structure Row (V : Type) where
  rep : P V
  coeff : V → P V

def merge (a b : Row V) (right : P V) : Row V :=
  ⟨a.rep*b.rep,fun i => a.coeff i*right + a.rep*b.coeff i⟩

def interp (x : V) (q : P V) (a b : Row V) : Row V :=
  ⟨(1+X x)*a.rep+X x*b.rep,fun i => (1+X x)*a.coeff i+X x*b.coeff i + (if x=i then q else 0)⟩

/-- A table is addressed by the restriction of σ to the current bag.
    A single child table at a forget node is used twice, not rebuilt. -/
def row : Tree V → (V → Bool) → Row V
  | .leaf c, σ => ⟨(leaf c).original σ,fun _ => 0⟩
  | .join a b, σ => merge (a.row σ) (b.row σ) (b.original σ)
  | .forget x a, σ => interp x (a.delta σ x false+a.delta σ x true)
      (a.row (Function.update σ x false)) (a.row (Function.update σ x true))

def size : Tree V → ℕ
  | .leaf f => f.n+1
  | .join a b => a.size + b.size + 1
  | .forget _ a => a.size+1

def width : Tree V → ℕ
  | .leaf f => f.boundary.card
  | .join a b => max (a.bag ∪ b.bag).card (max a.width b.width)
  | .forget _ a => a.width

variable [Fintype V]

def linear (c z : V → P V) : P V := ∑ i, c i * z i

def Good (t : Tree V) (σ : V → Bool) : Prop :=
  let r := t.row σ
  Multi t.inside r.rep ∧ linear r.coeff (fun _ => 0) = 0 ∧
  t.original σ = r.rep + linear r.coeff boolEq ∧
  r.rep.totalDegree ≤ t.D+t.K ∧
  ∀ i, r.coeff i ≠ 0 → (r.coeff i).totalDegree + 2 ≤ t.D+t.K

/-- One table per node. A jet needs at most five binary operations per
    source gate. Two such passes suffice at a forget node, followed by
    interpolation of the representative and every correction coefficient. -/
def work : Tree V → ℕ
  | .leaf f => 2^f.boundary.card * f.n
  | .join a b => a.work+b.work+2^(a.bag ∪ b.bag).card*(2+3*Fintype.card V)
  | .forget x a => a.work+2^(a.bag.erase x).card*(10*a.size+7+4*Fintype.card V)

def Result (t : Tree V) : Prop :=
  (∀ σ, t.Good σ) ∧
  (∀ σ τ, (∀ i ∈ t.bag, σ i = τ i) → t.row σ = t.row τ) ∧
  Fintype.card (t.bag → Bool) = 2^t.bag.card ∧
  t.work ≤ 2^t.width * t.size * (10*t.size+7+4*Fintype.card V)
end Tree
end P06BagLift


