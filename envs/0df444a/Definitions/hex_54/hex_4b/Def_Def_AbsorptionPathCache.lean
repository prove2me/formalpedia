-- Prove2me | Definitions.hex_54.hex_4b.Def_Def_AbsorptionPathCache
-- name    : Def_AbsorptionPathCache
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:17:54.59912+00:00
-- url     : https://prove2.me/theorems/544be6db-12be-54b5-89ba-b0b9d0613613
-- title:
--   Support-disjoint gate DAGs, assigned path unions and shared certificates
-- statement:
--   Defines homogeneous Boolean-polynomial AND/OR DAG semantics and syntactic supports, valid nonempty-target requests with explicit paths and endpoint assignments, distinct directed-edge unions for each typed endpoint, a shared arithmetic circuit with actual gate counting and output indices, factor identities, and the three zero-placeholder local clause certificates and their degree bounds. The added arithmetic circuit reads existing original node-polynomial inputs; path discovery and source-gate construction are not charged.
-- source:
--   Research candidate events P06:382–385; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-30/P06v220261130T021945Z01-P06v220261130T021945Z01.jsonl line 1.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace AbsorptionPathCache

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

inductive Node (n s : ℕ)
  | variable (x : Fin n)
  | constant (c : F2)
  | gate (left right : Fin s)

def normalized {n : ℕ} (isAnd : Bool) (p : Poly n) : Poly n :=
  if isAnd then p else 1 + p

def gateValue {n : ℕ} (isAnd : Bool) (p q : Poly n) : Poly n :=
  if isAnd then p * q else 1 + (1 + p) * (1 + q)

structure Graph (n s : ℕ) where
  isAnd : Bool
  node : Fin s → Node n s
  value : Fin s → Poly n
  support : Fin s → Finset (Fin n)
  correct : ∀ v, match node v with
    | .variable x => value v = MvPolynomial.X x ∧ support v = {x}
    | .constant c => value v = MvPolynomial.C c ∧ support v = ∅
    | .gate l r =>
        v.val < l.val ∧ v.val < r.val ∧
        Disjoint (support l) (support r) ∧
        support v = support l ∪ support r ∧
        value v = gateValue isAnd (value l) (value r)

def child {n s : ℕ} (g : Graph n s) (a b : Fin s) : Prop :=
  ∃ l r, g.node a = .gate l r ∧ (b = l ∨ b = r)

def validPath {n s : ℕ} (g : Graph n s) : Fin s → List (Fin s) → Fin s → Prop
  | v, [], target => v = target
  | v, w :: rest, target => child g v w ∧ validPath g w rest target

def pathEdges {s : ℕ} : Fin s → List (Fin s) → List (Fin s × Fin s)
  | _, [] => []
  | v, w :: rest => (v, w) :: pathEdges w rest

structure Request (s : ℕ) where
  root : Fin s
  target : Fin s
  path : List (Fin s)
  endpoint : Sum (Fin s) (Fin s)

def requestValid {n s : ℕ} (g : Graph n s) (r : Request s) : Prop :=
  validPath g r.root r.path r.target ∧ (g.support r.target).Nonempty ∧
    (r.endpoint = Sum.inl r.root ∨ r.endpoint = Sum.inr r.target)

def endpointEdges {s q : ℕ} (requests : Fin q → Request s)
    (ep : Sum (Fin s) (Fin s)) : Finset (Fin s × Fin s) :=
  (Finset.univ.filter fun i => (requests i).endpoint = ep).biUnion fun i =>
    ((pathEdges (requests i).root (requests i).path).toFinset)

def totalGroupedEdges {s q : ℕ} (requests : Fin q → Request s) : ℕ :=
  ∑ ep : Sum (Fin s) (Fin s), (endpointEdges requests ep).card

inductive Gate (s : ℕ)
  | input (node : Fin s)
  | one
  | add (left right : ℕ)
  | mul (left right : ℕ)

def gateWellFormed {s : ℕ} (i : ℕ) : Gate s → Prop
  | .input _ => True
  | .one => True
  | .add a b => a < i ∧ b < i
  | .mul a b => a < i ∧ b < i

def circuitWellFormed {s : ℕ} (gates : List (Gate s)) : Prop :=
  ∀ i gate, gates[i]? = some gate → gateWellFormed i gate

def evalGate {n s : ℕ} (g : Graph n s) (values : List (Poly n)) : Gate s → Poly n
  | .input v => g.value v
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def evalCircuit {n s : ℕ} (g : Graph n s) (gates : List (Gate s)) : List (Poly n) :=
  gates.foldl (fun values gate => values ++ [evalGate g values gate]) []

def arithmeticCost {s : ℕ} (gates : List (Gate s)) : ℕ :=
  (gates.filter fun gate => match gate with
    | .input _ => false
    | _ => true).length

abbrev CertPoly (n : ℕ) := MvPolynomial (Fin n ⊕ Unit) F2

def booleanDefect {n : ℕ} (p : Poly n) : Poly n := p * (1 + p)

def defectCertificate {n : ℕ} (q : Poly n) : CertPoly n :=
  MvPolynomial.rename Sum.inl q * MvPolynomial.X (Sum.inr ())

def substituteDefect {n : ℕ} (p : Poly n) (cert : CertPoly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun x => match x with
      | .inl i => MvPolynomial.X i
      | .inr _ => booleanDefect p) cert

def zeroPlaceholder {n : ℕ} (cert : CertPoly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun x => match x with
      | .inl i => MvPolynomial.X i
      | .inr _ => 0) cert

def outerAndViolation {n : ℕ} (p r : Poly n) : Fin 3 → Poly n
  | 0 => p * (1 + p)
  | 1 => (1 + r) * p
  | 2 => p * r * (1 + p)

def outerOrViolation {n : ℕ} (p r : Poly n) : Fin 3 → Poly n
  | 0 => p * (1 + p)
  | 1 => r * (1 + p)
  | 2 => (1 + p) * (1 + r) * p

def FullStatement : Prop :=
  ∀ (n s q : ℕ) (g : Graph n s) (requests : Fin q → Request s),
    (∀ i, requestValid g (requests i)) →
    ∃ (gates : List (Gate s)) (output : Fin q → ℕ) (coeff : Fin q → Fin 3 → ℕ),
      circuitWellFormed gates ∧
      arithmeticCost gates ≤ 2 * totalGroupedEdges requests + 1 + q ∧
      ∀ i, output i < gates.length ∧ (∀ j, coeff i j < gates.length) ∧
        let h := (evalCircuit g gates).getD (output i) 0
        let p := g.value (requests i).target
        let r := g.value (requests i).root
        normalized g.isAnd r = normalized g.isAnd p * h ∧
        h.totalDegree ≤ n ∧
        ∀ j, let c := (evalCircuit g gates).getD (coeff i j) 0
          let cert := defectCertificate c
          let violation := if g.isAnd then outerOrViolation p r j else outerAndViolation p r j
          zeroPlaceholder cert = 0 ∧
          substituteDefect p cert = violation ∧
          violation.totalDegree ≤ 3 * n

end AbsorptionPathCache


