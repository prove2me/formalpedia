-- Prove2me | Definitions.hex_c1.hex_14.Def_P06_HiddenEliminationIPSModel
-- name    : P06_HiddenEliminationIPSModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:21:18.387767+00:00
-- url     : https://prove2.me/theorems/c11494dd-cb82-5ba2-bcf3-c745bc6af9d3
-- title:
--   Native F₂ clause slots and parallel elimination of one hidden variable per clause
-- statement:
--   A finite grouped CNF with visible clauses, positive and negative hidden requirements and mixed-polarity clauses. Defines native violation polynomials with multiplicities, Boolean defect slots, distinct non-tautological visible resolvents, a polynomial witness for hidden inputs and substitution of ordinary IPS certificates.
-- source:
--   P06:v3:20261218T053545Z:01, Parallel elimination when clauses have at most one hidden variable. Formalization of the algebraic transport and extension equivalence only.

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

noncomputable section
namespace HiddenIPS
open MvPolynomial
abbrev K := ZMod 2
abbrev P (A : Type) := MvPolynomial A K
abbrev Lit (n : Nat) := Fin n × Bool
variable {V U D S T : Type} {n m : Nat}

def defect (p : P V) := p*p+p
def bit (i : V) : P V := defect (X i)

def atZero (c : P (V ⊕ S)) : P V := bind₁ (Sum.elim X 0) c
def plug (v : V → P D) (F : S → P D) (c : P (V ⊕ S)) := bind₁ (Sum.elim v F) c

def Cert (v : V → P D) (F : S → P D) (c : P (V ⊕ S)) :=
  atZero c = 0 ∧ plug v F c = 1

inductive Linear : P (V ⊕ S) → Prop where
  | zero : Linear 0
  | slot (j : S) : Linear (X (.inr j))
  | plus {p q} : Linear p → Linear q → Linear (p+q)
  | times (a : P V) {p} : Linear p → Linear (rename Sum.inl a * p)

def translate (f : V → P U) (r : S → P (U ⊕ T)) (c : P (V ⊕ S)) : P (U ⊕ T) :=
  bind₁ (Sum.elim (fun i => rename Sum.inl (f i)) r) c

/-- U describes exactly the raw inputs made available to the translated proof. -/
def Pull (F : S → P V) (G : T → P D) (v : U → P D) (f : V → P U) : Prop :=
  ∃ r : S → P (U ⊕ T),
    (∀ j, Linear (r j) ∧ atZero (r j) = 0 ∧ plug v G (r j) = bind₁ v (bind₁ f (F j))) ∧
    (∀ c, Cert X F c → Cert v G (translate f r c)) ∧
    (∀ c, Linear c → Linear (translate f r c))

/-- A visible body and a nonempty run of one hidden literal. -/
structure Arm (n : Nat) where
  body : List (Lit n)
  extra : Nat

/-- A clause using both polarities of the same hidden variable. -/
structure Mixed (n m : Nat) where
  body : List (Lit n)
  hidden : Fin m
  rest : List Bool

structure Instance (n m : Nat) where
  retained : Nat
  visible : Fin retained → List (Lit n)
  posCount : Fin m → Nat
  negCount : Fin m → Nat
  pos : (u : Fin m) → Fin (posCount u) → Arm n
  neg : (u : Fin m) → Fin (negCount u) → Arm n
  mixedCount : Nat
  mixed : Fin mixedCount → Mixed n m

abbrev Full (n m : Nat) := Fin n ⊕ Fin m

def lit (l : Lit n) : P (Fin n) := if l.2 then 1 + X l.1 else X l.1
def body (a : List (Lit n)) : P (Fin n) := (a.map lit).prod
def reduced (a : Finset (Lit n)) : P (Fin n) := ∏ l ∈ a, lit l
def consistent (a : Finset (Lit n)) := ∀ i, (i,false) ∈ a → (i,true) ∉ a

def vis (i : Fin n) : P (Full n m) := X (.inl i)
def hid (u : Fin m) : P (Full n m) := X (.inr u)
def embed (p : P (Fin n)) : P (Full n m) := bind₁ vis p

def mixedPoly (c : Mixed n m) : P (Full n m) :=
  embed (body c.body) * (hid c.hidden * (1+hid c.hidden)) *
    (c.rest.map (fun b => if b then 1+hid c.hidden else hid c.hidden)).prod

variable (I : Instance n m)
abbrev Pos := (u : Fin m) × Fin (I.posCount u)
abbrev Neg := (u : Fin m) × Fin (I.negCount u)
abbrev Original := Fin I.retained ⊕ Pos I ⊕ Neg I ⊕ Fin I.mixedCount ⊕ Full n m

def original : Original I → P (Full n m)
  | .inl i => embed (body (I.visible i))
  | .inr (.inl ⟨u,i⟩) => embed (body (I.pos u i).body) * (1+hid u)^((I.pos u i).extra+1)
  | .inr (.inr (.inl ⟨u,i⟩)) => embed (body (I.neg u i).body) * (hid u)^((I.neg u i).extra+1)
  | .inr (.inr (.inr (.inl i))) => mixedPoly (I.mixed i)
  | .inr (.inr (.inr (.inr i))) => bit i

def pairs (u : Fin m) (i : Fin (I.posCount u)) (j : Fin (I.negCount u)) :=
  (I.pos u i).body ++ (I.neg u j).body

abbrev Resolvent := {a : Finset (Lit n) // consistent a ∧ ∃ u i j, (pairs I u i j).toFinset = a}
abbrev QuotSlot := Fin I.retained ⊕ Resolvent I ⊕ Fin n

def quotient : QuotSlot I → P (Fin n)
  | .inl i => body (I.visible i)
  | .inr (.inl a) => reduced a.val
  | .inr (.inr i) => bit i

def witness (u : Fin m) : P (Fin n) :=
  1 + ∏ i, (1 + body (I.pos u i).body)

def project : Full n m → P (Fin n) := Sum.elim X (witness I)

def Single : Prop :=
  (∀ u i, (I.pos u i).extra = 0) ∧ (∀ u j, (I.neg u j).extra = 0)

def Correction (a : List (Lit n)) : Prop :=
  ∃ c : P (Fin n ⊕ Fin n), Linear c ∧ atZero c = 0 ∧
    (consistent a.toFinset → plug X bit c = reduced a.toFinset + body a) ∧
    (¬ consistent a.toFinset → plug X bit c = body a)

def Satisfies (F : S → P V) (a : V → K) : Prop := ∀ j, aeval a (F j) = 0

def Statement : Prop :=
  Pull (quotient I) (original I) X vis ∧
  Pull (original I) (quotient I) X (project I) ∧
  (Single I → Pull (quotient I) (original I) vis X) ∧
  (∀ u i j, Correction (pairs I u i j)) ∧
  (∀ a : Fin n → K, Satisfies (quotient I) a ↔
    ∃ b : Fin m → K, Satisfies (original I) (Sum.elim a b))

end HiddenIPS


