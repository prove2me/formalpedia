-- Prove2me | Definitions.hex_de.hex_be.Def_P06NAETransfer
-- name    : P06NAETransfer
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:25:38.792232+00:00
-- url     : https://prove2.me/theorems/debe5ed1-a39e-5cbe-a134-0405ad3f396f
-- title:
--   Paired and compressed NAE source polynomials, semantic degree and shared gates
-- statement:
--   A ternary not-all-equal constraint has two cubic violations, or a single sum of these violations, with Boolean slots retained. Expressions are evaluated over arbitrary characteristic-two commutative rings. Degree is semantic total degree via an equivalent bounded-degree expression, counting ordinary variables as well as slots. Size bounds the number of binary gates in an inventory covering all compound subexpressions; identical subexpressions may share one gate.
-- source:
--   Ordinary ternary NAE certificate bridge, 11 December 2026. Gate inventory and semantic degree formulation.

import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace TripleNAE

/-- A tree denotes the output polynomial. A gate inventory can share any
    repeated subtree; leaves cost no binary arithmetic gates. -/
inductive Exp (A : Type) where
  | one
  | atom (i : A)
  | add (a b : Exp A)
  | mul (a b : Exp A)

variable {A B R V : Type} {n : Nat}

def ev [CommRing R] (v : A → R) : Exp A → R
  | .one => 1
  | .atom i => v i
  | .add a b => ev v a + ev v b
  | .mul a b => ev v a * ev v b

def deg : Exp A → Nat
  | .one => 0
  | .atom _ => 1
  | .add a b => max (deg a) (deg b)
  | .mul a b => deg a + deg b

def subst (f : A → Exp B) : Exp A → Exp B
  | .one => .one
  | .atom i => f i
  | .add a b => .add (subst f a) (subst f b)
  | .mul a b => .mul (subst f a) (subst f b)

def gates : Exp A → List (Exp A)
  | .one | .atom _ => []
  | .add a b => .add a b :: (gates a ++ gates b)
  | .mul a b => .mul a b :: (gates a ++ gates b)

def Size (p : Exp A) (s : Nat) := ∃ L : List (Exp A), L.length ≤ s ∧ ∀ a ∈ gates p, a ∈ L

/-- The formal polynomial may have cancellation: a second presentation
    witnesses semantic total degree without changing the costed circuit. -/
def Degree (p : Exp A) (d : Nat) : Prop :=
  ∃ q, deg q ≤ d ∧ ∀ (R : Type) [CommRing R], (2:R) = 0 → ∀ v : A → R, ev v q = ev v p

abbrev Triples (V : Type) (n : Nat) := Fin n → V × V × V
inductive Old (V : Type) (n : Nat) where
  | x (i : V)
  | bool (i : V)
  | left (j : Fin n)
  | right (j : Fin n)
inductive New (V : Type) (n : Nat) where
  | x (i : V)
  | bool (i : V)
  | pair (j : Fin n)

def old [CommRing R] (E : Triples V n) (v : V → R) : Old V n → R
  | .x i => v i
  | .bool i => v i*v i + v i
  | .left j => v (E j).1 * v (E j).2.1 * v (E j).2.2
  | .right j => (1+v (E j).1) * (1+v (E j).2.1) * (1+v (E j).2.2)

def new [CommRing R] (E : Triples V n) (v : V → R) : New V n → R
  | .x i => v i
  | .bool i => v i*v i + v i
  | .pair j => old E v (.left j) + old E v (.right j)

def oldZero [CommRing R] (v : V → R) : Old V n → R
  | .x i => v i
  | _ => 0

def newZero [CommRing R] (v : V → R) : New V n → R
  | .x i => v i
  | _ => 0

def leftRep (E : Triples V n) (j : Fin n) : Exp (New V n) := .add (.mul (.atom (.x (E j).1)) (.atom (.pair j)))
      (.mul (.add (.add .one (.atom (.x (E j).2.1))) (.atom (.x (E j).2.2))) (.atom (.bool (E j).1)))

def forward (E : Triples V n) : Old V n → Exp (New V n)
  | .x i => .atom (.x i)
  | .bool i => .atom (.bool i)
  | .left j => leftRep E j
  | .right j => .add (.atom (.pair j)) (leftRep E j)

def backward : New V n → Exp (Old V n)
  | .x i => .atom (.x i)
  | .bool i => .atom (.bool i)
  | .pair j => .add (.atom (.left j)) (.atom (.right j))

def Original (E : Triples V n) (p : Exp (Old V n)) (d s : Nat) :=
  Degree p d ∧ Size p s ∧ ∀ (R : Type) [CommRing R], (2:R) = 0 → ∀ v : V → R,
    ev (oldZero v) p = 0 ∧ ev (old E v) p = 1

def Reduced (E : Triples V n) (p : Exp (New V n)) (d s : Nat) :=
  Degree p d ∧ Size p s ∧ ∀ (R : Type) [CommRing R], (2:R) = 0 → ∀ v : V → R,
    ev (newZero v) p = 0 ∧ ev (new E v) p = 1

end TripleNAE


