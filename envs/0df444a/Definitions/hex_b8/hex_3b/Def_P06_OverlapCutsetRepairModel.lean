-- Prove2me | Definitions.hex_b8.hex_3b.Def_P06_OverlapCutsetRepairModel
-- name    : P06_OverlapCutsetRepairModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:33:43.701748+00:00
-- url     : https://prove2.me/theorems/b83bace1-1dfe-5f61-806c-63c7bffda799
-- title:
--   Raw-support cutsets and shared-wire Boolean repairs for source DAGs over F₂
-- statement:
--   Models a binary arithmetic DAG in clause slots only, with raw-variable support and syntactic degree tracked at each gate. Native clauses are literal lists. A common set T covers overlaps at multiplication gates and repeated raw indices within clauses. The output model uses disjoint raw, clause and Boolean slots with shared binary gates.
-- source:
--   P06:v3:20261218T061545Z:01, Share ordinary Boolean corrections for circuits with a small global support-overlap cutset. Formalized by recursively splitting one cut variable at a time.

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

noncomputable section
namespace CutsetIPS
open MvPolynomial
abbrev K := ZMod 2
abbrev P (n : Nat) := MvPolynomial (Fin n) K
abbrev Lit (n : Nat) := Fin n × Bool
abbrev CNF (n m : Nat) := Fin m → List (Lit n)
abbrev Slot (n m : Nat) := Fin n ⊕ Fin m ⊕ Fin n
abbrev Cert (n m : Nat) := MvPolynomial (Slot n m) K
variable {n m : Nat}

def factor (v : Fin n → P n) (l : Lit n) := if l.2 then 1 + v l.1 else v l.1
def body (v : Fin n → P n) (a : List (Lit n)) : P n := (a.map (factor v)).prod
def native (F : CNF n m) (j : Fin m) := body X (F j)
def bit (i : Fin n) : P n := X i * X i + X i

def raw (p : P n) : Cert n m := rename Sum.inl p
def source (p : P m) : Cert n m := rename (fun j => Sum.inr (Sum.inl j)) p
def z (i : Fin n) : Cert n m := X (.inr (.inr i))
def sub (f : Fin m → P n) (b : Fin n → P n) : Cert n m →ₐ[K] P n :=
  bind₁ (Sum.elim X (Sum.elim f b))
def spec (F : CNF n m) := sub (native F) bit

inductive Linear : Cert n m → Prop where
  | zero : Linear 0
  | slot (i : Fin n) : Linear (z i)
  | plus {p q} : Linear p → Linear q → Linear (p+q)
  | times (a : P n) {p} : Linear p → Linear (raw a * p)

structure Node (n m : Nat) where
  val : P m
  support : Finset (Fin n)
  degree : Nat

def zeroNode : Node n m := ⟨0,∅,0⟩
def oneNode : Node n m := ⟨1,∅,0⟩
def leaf (F : CNF n m) (j : Fin m) : Node n m := ⟨X j,((F j).map Prod.fst).toFinset,1⟩
def plus (p q : Node n m) : Node n m :=
  ⟨p.val + q.val,p.support ∪ q.support,max p.degree q.degree⟩
def times (p q : Node n m) : Node n m :=
  ⟨p.val * q.val,p.support ∪ q.support,p.degree + q.degree⟩

/-- Source gates retain earlier annotated wires. The overlap check is on raw variables. -/
inductive DAG (F : CNF n m) (T : Finset (Fin n)) : Nat → Set (Node n m) → Prop where
  | inputs : DAG F T 0 {p | p = zeroNode ∨ p = oneNode ∨ ∃ j, p = leaf F j}
  | add {s U p q} : DAG F T s U → p ∈ U → q ∈ U → DAG F T (s+1) (insert (plus p q) U)
  | mul {s U p q} : DAG F T s U → p ∈ U → q ∈ U → p.support ∩ q.support ⊆ T →
      DAG F T (s+1) (insert (times p q) U)

/-- Repeated raw indices in a native product must be among the cut variables. -/
def LeafCover (F : CNF n m) (T : Finset (Fin n)) :=
  ∀ j, (F j).Pairwise (fun l r => l.1 = r.1 → l.1 ∈ T)

inductive Built : Nat → Set (Cert n m) → Prop where
  | inputs : Built 0 {p | p = 0 ∨ p = 1 ∨ ∃ i, p = X i}
  | add {b s p q} : Built b s → p ∈ s → q ∈ s → Built (b+1) (insert (p+q) s)
  | mul {b s p q} : Built b s → p ∈ s → q ∈ s → Built (b+1) (insert (p*q) s)
  | join {b c s t} : Built b s → Built c t → Built (b+c) (s ∪ t)
  | pad {b c s} : Built b s → b ≤ c → Built c s

def budget (s m w t : Nat) := s + (2^t - 1) * (10*s + 16*m*w + 8)

def Statement (F : CNF n m) (T : Finset (Fin n)) (g : Node n m) (s w : Nat) : Prop :=
  ∃ r : Cert n m, Linear r ∧ sub 0 0 r = 0 ∧ sub 0 0 (source g.val + r) = 0 ∧
    spec F (source g.val + r) = 1 ∧ r.totalDegree ≤ T.card + w*g.degree - 1 ∧
    (source g.val + r).totalDegree ≤ max g.degree (T.card + w*g.degree - 1) ∧
    ∃ t, Built (budget s m w T.card) t ∧ source g.val + r ∈ t

end CutsetIPS


