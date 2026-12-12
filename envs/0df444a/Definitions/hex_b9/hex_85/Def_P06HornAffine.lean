-- Prove2me | Definitions.hex_b9.hex_85.Def_P06HornAffine
-- name    : P06HornAffine
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:31:03.840009+00:00
-- url     : https://prove2.me/theorems/b9858521-cd0f-5b3d-963d-0c9b1e97cb21
-- title:
--   Horn closure and expanded source-linear certificates for affine conflicts
-- statement:
--   A Horn rule has a finite squarefree body and an optional head. Each affine row has a finite support and a right hand side over $\mathbb F_2$. A supplied basis is a subfamily of actual rows defining the same Boolean solution set; it need not be minimal. A certificate for $p$ is a list of monomial multipliers each attached to one actual Horn, affine, or Boolean generator whose products sum to $p$ in the ordinary polynomial ring. Each summand has source degree the multiplier length plus one. These representations are linear in the generator placeholders and automatically vanish when the placeholders are cleared.
-- source:
--   Horn closure and affine-indicator source certificates, 12 December 2026. The statement uses a supplied subfamily of original equations and explicit term and degree counts.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace P06HornAffine

noncomputable section

abbrev Support (n : Nat) := Finset (Fin n)

/-- A Horn clause `∧ body → head`; `none` denotes a negative Horn clause. -/
structure HornRule (n : Nat) where
  body : Support n
  head : Option (Fin n)
  head_not_in_body : ∀ i, head = some i → i ∉ body
  deriving DecidableEq

/-- A row `∑_{i ∈ support} x_i = rhs` over `F₂`. -/
structure AffineRow (n : Nat) where
  support : Support n
  rhs : Bool
  deriving DecidableEq

def ruleSatisfied {n : Nat} (r : HornRule n) (s : Support n) : Prop :=
  r.body ⊆ s → match r.head with
    | some i => i ∈ s
    | none => False

abbrev Poly (n : Nat) := MvPolynomial (Fin n) (ZMod 2)

def wordPoly {n : Nat} (s : Support n) : Poly n :=
  ∏ i ∈ s, MvPolynomial.X i

def hornSource {n : Nat} (r : HornRule n) : Poly n :=
  match r.head with
  | some i => wordPoly r.body * (1 + MvPolynomial.X i)
  | none => wordPoly r.body

def affineSource {n : Nat} (r : AffineRow n) : Poly n :=
  (if r.rhs then 1 else 0) + (r.support.toList.map MvPolynomial.X).sum

def booleanSource {n : Nat} (i : Fin n) : Poly n :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

variable {n : Nat}
open MvPolynomial
abbrev Horn (n : Nat) := List (HornRule n)
abbrev Rows (n : Nat) := List (AffineRow n)

def point (s : Support n) (i : Fin n) : ZMod 2 := if i ∈ s then 1 else 0

def closed (H : Horn n) (s : Support n) := ∀ h ∈ H, ruleSatisfied h s

def accepts (A : Rows n) (s : Support n) := ∀ a ∈ A, eval (point s) (affineSource a) = 0

def Inconsistent (H : Horn n) (A : Rows n) := ∀ s, closed H s → ¬ accepts A s

/-- An actual-row basis: each basis row is present, and satisfying the
    selected equations implies all the original equations. No width bound. -/
def Basis (A B : Rows n) := (∀ a ∈ B, a ∈ A) ∧ (∀ s, accepts B s → accepts A s)

/-- A source-linear certificate represented as an expanded list of terms.
    Each pair is a multiplier word and one real generator. -/
def allowed (H : Horn n) (A : Rows n) (q : Poly n) : Prop :=
  (∃ h ∈ H, q = hornSource h) ∨ (∃ a ∈ A, q = affineSource a) ∨ ∃ i, q = booleanSource i

def mono (w : List (Fin n)) : Poly n := (w.map MvPolynomial.X).prod

def cert (H : Horn n) (A : Rows n) (d cost : Nat) (p : Poly n) :=
  ∃ L : List (List (Fin n) × Poly n), L.length ≤ cost ∧
    (∀ t ∈ L, t.1.length+1 ≤ d ∧ allowed H A t.2) ∧
    (L.map fun t => mono t.1 * t.2).sum = p

end
end P06HornAffine


