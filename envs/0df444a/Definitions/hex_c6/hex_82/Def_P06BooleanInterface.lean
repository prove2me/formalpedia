-- Prove2me | Definitions.hex_c6.hex_82.Def_P06BooleanInterface
-- name    : P06BooleanInterface
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:43:58.87938+00:00
-- url     : https://prove2.me/theorems/c682be4d-90af-53e4-87d4-4a28bd0d2dcc
-- title:
--   Truth-table modules and charged source-linear straight-line proofs over a Boolean interface
-- statement:
--   A topologically supplied module has boundary wires indexed by $\{0,\ldots,k-1\}$, input and truth-table gate rows, level labels and truth tables on those boundary bits. Sources are supplied Booleanity lifts of degree at most $L$ and the genuine gate violation slots. A Step forms a source-linear expression by adding results and scaling by signed wire literals. Its ordinary polynomial index is the value after substituting the sources; all expressions vanish at zero sources. Build records such steps with sharing and cumulative arithmetic cost. The normal form is the signed-cube interpolation polynomial.
-- source:
--   Small-interface truth-table normalization, December 2026. The proof uses assignment-indexed mismatch sharing rather than expanding compositions of gate polynomials.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace P06BooleanInterface
open MvPolynomial

abbrev Poly := MvPolynomial ℕ (ZMod 2)
abbrev Bits (k : Nat) := Fin k → Bool
abbrev Table (k : Nat) := Bits k → Nat → Bool
abbrev Store := Poly → Nat → Prop
variable {k : Nat}

def lit (i : Nat) (b : Bool) : Poly := if b then X i else 1+X i

def cube (α : Bits k) : Poly := ∏ i : Fin k, lit i.val (α i)

def interp (A : Table k) (u : Nat) : Poly :=
  ∑ α : Bits k, cube α * (if A α u then 1 else 0)

def point (α : Bits k) (i : Nat) : ZMod 2 :=
  if h : i < k then (if α ⟨i,h⟩ then 1 else 0) else 0

inductive Row (k : Nat) where
  | input (i : Fin k)
  | gate (u : Nat) (vs : List Nat) (f : List Bool → Bool)

def out : Row k → Nat
  | .input i => i.val
  | .gate u _ _ => u

/-- Rows are stored in reverse topological order. The annotation gives each
    wire a truth table and a level, strictly increasing across gate edges. -/
inductive Valid (A : Table k) (h : Nat → Nat) (d : Nat) : List (Row k) → Prop where
  | nil : Valid A h d []
  | input {C} {i : Fin k} : Valid A h d C → (∀ α, A α i.val = α i) → Valid A h d (.input i :: C)
  | gate {C u} {vs : List Nat} {f : List Bool → Bool} : Valid A h d C → vs.length ≤ d → 0 < h u →
      (∀ v ∈ vs, v ∈ C.map out ∧ h v < h u) →
      (∀ α, A α u = f (vs.map (A α))) → Valid A h d (.gate u vs f :: C)

def matchInputs (vs : List Nat) (s : Nat → Bool) : Poly :=
  (vs.map fun v => lit v (s v)).prod

/-- Only supplied degree-L Booleanity lifts and actual truth-table violation
    slots. Repeated children use a consistent tuple of wire values. -/
inductive Sources (C : List (Row k)) (L : Nat) : Store where
  | bool (i : Fin k) : Row.input i ∈ C → Sources C L (X i.val ^ 2 + X i.val) L
  | clause (u : Nat) (vs : List Nat) (f : List Bool → Bool) (s : Nat → Bool) :
      Row.gate u vs f ∈ C → Sources C L (lit u (!(f (vs.map s))) * matchInputs vs s) 1

/-- A source-linear expression with substituted ordinary polynomial p,
    source degree at most D and at most c new binary arithmetic gates.
    Reading a stored result is free. Scaling by a signed literal costs at
    most two gates and raises degree by at most one. -/
inductive Step (M : Store) : Poly → Nat → Nat → Prop where
  | zero : Step M 0 0 0
  | read {p D} : M p D → Step M p D 0
  | add {p q D E c w} : Step M p D c → Step M q E w → Step M (p+q) (max D E) (c+w+1)
  | scale {p D c} (i : Nat) (b : Bool) : Step M p D c → Step M (lit i b * p) (D+1) (c+2)
  | bound {p D E c w} : Step M p D c → D ≤ E → c ≤ w → Step M p E w

/-- A shared straight-line computation, starting from the supplied sources.
    Each extension records precisely one already justified expression. -/
inductive Build (S : Store) : Store → Nat → Prop where
  | start : Build S S 0
  | record {M p D c w} : Build S M c → Step M p D w →
      Build S (fun q E => M q E ∨ (q = p ∧ E = D)) (c+w)

def cap (k L d level : Nat) := L+k+1+(d+1)*level

def Normalizes (A : Table k) (h : Nat → Nat) (d L : Nat) (C : List (Row k)) : Prop :=
  ∃ M, Build (Sources C L) M (C.length * (2^k * (2*k+3*d+3))) ∧
    ∀ u ∈ C.map out,
      Step M (X u + interp A u) (cap k L d (h u)) (2^k) ∧
      (∀ j, degreeOf j (interp A u) ≤ if j < k then 1 else 0) ∧
      (∀ α, eval (point α) (interp A u) = if A α u then 1 else 0)

end P06BooleanInterface
end


