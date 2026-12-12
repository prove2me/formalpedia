-- Prove2me | Definitions.hex_90.hex_25.Def_P06Simultaneous
-- name    : P06Simultaneous
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:12:58.648535+00:00
-- url     : https://prove2.me/theorems/9025a7e0-c53d-50d0-ae9b-7aa21fb14516
-- title:
--   Simultaneous prefix substitution on a shared arithmetic DAG
-- statement:
--   Binary arithmetic gates point to earlier wires. For each wire retain its mixed values after each substitution prefix and all adjacent divided differences. The semantic degree is the maximum weighted sum of exponents over the actual polynomial support.
-- source:
--   P06 simultaneous substitution, 12 December 2026, 15:29 and 15:39 UTC.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace P06Simultaneous
open MvPolynomial

abbrev Base := MvPolynomial ℕ (ZMod 2)
abbrev Label (k : ℕ) := ℕ ⊕ Fin k
abbrev Poly (k : ℕ) := MvPolynomial (Label k) (ZMod 2)
variable {k n : ℕ}

/-- Old inputs are indexed on the left. On the right, the first `j` inputs
    are replaced simultaneously by the given external wires. -/
def substAt (A : Fin k → Base) (j : ℕ) : Label k → Poly k
  | .inl x => X (.inl x)
  | .inr i => if i.val < j then rename Sum.inl (A i) else X (.inr i)

def wt (A : Fin k → Base) : Label k → ℕ
  | .inl _ => 1
  | .inr i => max 1 (A i).totalDegree

def degree (A : Fin k → Base) (p : Poly k) : ℕ :=
  p.support.sup fun e => e.sum fun v a => wt A v * a

def pivot (A : Fin k → Base) (i : Fin k) : Poly k := X (.inr i) + rename Sum.inl (A i)

/-- A gate may refer to any of the previous n wires, including the same wire twice. -/
inductive Gate (k n : ℕ) where
  | lit : ZMod 2 → Gate k n
  | input : Label k → Gate k n
  | add : Fin n → Fin n → Gate k n
  | mul : Fin n → Fin n → Gate k n

inductive Dag (k : ℕ) : ℕ → Type where
  | empty : Dag k 0
  | push {n : ℕ} : Dag k n → Gate k n → Dag k (n+1)

def ordinary (h : Fin n → Poly k) : Gate k n → Poly k
  | .lit c => C c
  | .input v => X v
  | .add a b => h a + h b
  | .mul a b => h a * h b

structure Wire (k : ℕ) where
  mixed : ℕ → Poly k
  quotient : Fin k → Poly k

/-- A mixed array is accessed only at 0 through k. Its indexing by naturals
    avoids casts in the adjacent difference formula. -/
def liftGate (A : Fin k → Base) (h : Fin n → Wire k) : Gate k n → Wire k
  | .lit c => ⟨fun _ => C c,fun _ => 0⟩
  | .input v => ⟨fun j => substAt A j v,fun i => if v = .inr i then 1 else 0⟩
  | .add a b => ⟨fun j => (h a).mixed j + (h b).mixed j,
      fun i => (h a).quotient i + (h b).quotient i⟩
  | .mul a b => ⟨fun j => (h a).mixed j * (h b).mixed j,
      fun i => (h a).quotient i * (h b).mixed i.val +
        (h a).mixed (i.val+1) * (h b).quotient i⟩

def run {W : Type} (alg : ∀ {r : ℕ}, (Fin r → W) → Gate k r → W) :
    {s : ℕ} → Dag k s → Fin s → W
  | _, .empty => Fin.elim0
  | _, .push before g =>
    let h := run alg before
    Fin.cons (alg h g) h

/-- Binary arithmetic gates: k+1 mixed slots, one addition or two
    multiplications and one addition per quotient. Input wires are references. -/
def newGates : Gate k n → ℕ
  | .lit _ | .input _ => 0
  | .add _ _ => k+1 + k
  | .mul _ _ => k+1 + 3*k

def cost : {s : ℕ} → Dag k s → ℕ
  | _, .empty => 0
  | _, .push d g => cost d + newGates g

def Correct (A : Fin k → Base) (p : Poly k) (w : Wire k) : Prop :=
  (∀ j : ℕ, w.mixed j = bind₁ (substAt A j) p) ∧
  (∀ i : Fin k, w.mixed i.val + w.mixed (i.val+1) = pivot A i * w.quotient i)

def Result (A : Fin k → Base) (d : Dag k n) : Prop :=
  cost d ≤ n * (4*k+1) ∧ ∀ v : Fin n,
    let p := run ordinary d v
    let w := run (liftGate A) d v
    Correct A p w ∧ (∀ j, degree A (w.mixed j) ≤ degree A p) ∧
    p + w.mixed k = ∑ i, pivot A i * w.quotient i ∧
    ∀ i, w.quotient i ≠ 0 → degree A (w.quotient i) + wt A (.inr i) ≤ degree A p

end P06Simultaneous


