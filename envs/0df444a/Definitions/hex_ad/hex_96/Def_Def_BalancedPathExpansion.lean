-- Prove2me | Definitions.hex_ad.hex_96.Def_Def_BalancedPathExpansion
-- name    : Def_BalancedPathExpansion
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:24:17.767519+00:00
-- url     : https://prove2.me/theorems/ad9672e4-9076-55ba-951f-0163b7499686
-- title:
--   Shallow implication-path trees and coefficient expansion counts
-- statement:
--   Defines positive/negative literals, unit or binary clause edges with exact source axioms, connected shallow binary path trees, recursive F₂ placeholder certificates, expanded coefficient lists and product monomial-support counts, a concrete recursive arithmetic-node accounting, formal substitution, and the positive-chain endpoint units. The proposition takes both paths or the positive chain as input; path-finding and general 2-CNF implication-graph completeness are outside this statement.
-- source:
--   Research candidate event P06:366 and prerequisite P06:364; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-29/P06v220261129T224945Z01-P06v220261129T224945Z01.jsonl line 1.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace BalancedPathExpansion

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev Cert (n k : ℕ) := MvPolynomial (Fin n ⊕ Fin k) F2

inductive Lit (n : ℕ)
  | pos (i : Fin n)
  | neg (i : Fin n)
  deriving DecidableEq

def Lit.flip {n : ℕ} : Lit n → Lit n
  | .pos i => .neg i
  | .neg i => .pos i

def Lit.poly {n : ℕ} : Lit n → Poly n
  | .pos i => MvPolynomial.X i
  | .neg i => 1 + MvPolynomial.X i

def Lit.extraCost {n : ℕ} : Lit n → ℕ
  | .pos _ => 0
  | .neg _ => 2

structure Edge (n k : ℕ) where
  source : Lit n
  target : Lit n
  clause : Fin k
  unit : Bool

inductive PathTree (n k : ℕ)
  | leaf (edge : Edge n k)
  | split (left right : PathTree n k)

def PathTree.first {n k : ℕ} : PathTree n k → Lit n
  | .leaf e => e.source
  | .split l _ => l.first

def PathTree.last {n k : ℕ} : PathTree n k → Lit n
  | .leaf e => e.target
  | .split _ r => r.last

def PathTree.leaves {n k : ℕ} : PathTree n k → List (Edge n k)
  | .leaf e => [e]
  | .split l r => l.leaves ++ r.leaves

def PathTree.leafCount {n k : ℕ} (t : PathTree n k) : ℕ := t.leaves.length

def PathTree.height {n k : ℕ} : PathTree n k → ℕ
  | .leaf _ => 0
  | .split l r => 1 + max l.height r.height

def ceilLog2 (m : ℕ) : ℕ := if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

def PathTree.shallow {n k : ℕ} (t : PathTree n k) : Prop :=
  t.height ≤ ceilLog2 t.leafCount

def PathTree.valid {n k : ℕ} (clauses : Fin k → Poly n) : PathTree n k → Prop
  | .leaf e => if e.unit then
      e.target = e.source.flip ∧ clauses e.clause = e.source.poly
    else clauses e.clause = e.source.poly * (1 + e.target.poly)
  | .split l r => l.valid clauses ∧ r.valid clauses ∧ l.last = r.first

def embed {n k : ℕ} (p : Poly n) : Cert n k := MvPolynomial.rename Sum.inl p

def placeholder {n k : ℕ} (i : Fin k) : Cert n k := MvPolynomial.X (Sum.inr i)

def PathTree.certificate {n k : ℕ} : PathTree n k → Cert n k
  | .leaf e => if e.unit then embed e.source.poly * placeholder e.clause else placeholder e.clause
  | .split l r =>
      (1 + embed r.last.poly) * l.certificate + embed l.first.poly * r.certificate

def PathTree.coefficientTerms {n k : ℕ} : PathTree n k → List (Poly n × Fin k)
  | .leaf e => [(if e.unit then e.source.poly else 1, e.clause)]
  | .split l r =>
      (l.coefficientTerms.map fun pair => ((1 + r.last.poly) * pair.1, pair.2)) ++
      (r.coefficientTerms.map fun pair => (l.first.poly * pair.1, pair.2))

def PathTree.coefficientMass {n k : ℕ} (t : PathTree n k) : ℕ :=
  (t.coefficientTerms.map fun pair => pair.1.support.card).sum

def PathTree.productMass {n k : ℕ} (clauses : Fin k → Poly n) (t : PathTree n k) : ℕ :=
  (t.coefficientTerms.map fun pair => (pair.1 * clauses pair.2).support.card).sum

def PathTree.gateCost {n k : ℕ} : PathTree n k → ℕ
  | .leaf e => if e.unit then 1 + e.source.extraCost else 0
  | .split l r => l.gateCost + r.gateCost + 6 + r.last.extraCost + l.first.extraCost

def substitute {n k : ℕ} (clauses : Fin k → Poly n) (c : Cert n k) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr j => clauses j) c

def zeroPlaceholders {n k : ℕ} (c : Cert n k) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr _ => 0) c

def linearInPlaceholders {n k : ℕ} (c : Cert n k) : Prop :=
  ∃ coefficients : Fin k → Poly n,
    c = ∑ j : Fin k, embed (coefficients j) * placeholder j

def GeneralClaim : Prop :=
  ∀ (n k : ℕ) (clauses : Fin k → Poly n) (t u : PathTree n k),
    t.valid clauses → u.valid clauses → t.shallow → u.shallow →
    t.last = t.first.flip → u.first = t.first.flip → u.last = t.first →
    let m := t.leafCount + u.leafCount
    let h := max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount)
    let c := t.certificate + u.certificate
    zeroPlaceholders c = 0 ∧ substitute clauses c = 1 ∧ linearInPlaceholders c ∧
    c.totalDegree ≤ 2 + h ∧
    ((∀ e ∈ t.leaves ++ u.leaves, e.unit = false) → c.totalDegree ≤ 1 + h) ∧
    t.gateCost + u.gateCost + 1 ≤ 16 * m + 1 ∧
    t.coefficientMass + u.coefficientMass ≤ 4 * m * m ∧
    t.productMass clauses + u.productMass clauses ≤ 16 * m * m

def positiveEdge {n k : ℕ} (e : Edge (n + 1) k) : Prop :=
  ∃ (a b : Fin (n + 1)), e.source = .pos a ∧ e.target = .pos b ∧
    b.val = a.val + 1 ∧ e.unit = false

def startVar (n : ℕ) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
def endVar (n : ℕ) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩

def PositiveChainClaim : Prop :=
  ∀ (n k : ℕ) (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (firstUnit lastUnit : Fin k),
    0 < n → t.valid clauses → t.shallow →
    t.first = .pos (startVar n) → t.last = .pos (endVar n) →
    (∀ e ∈ t.leaves, positiveEdge e) →
    clauses firstUnit = 1 + MvPolynomial.X (startVar n) →
    clauses lastUnit = MvPolynomial.X (endVar n) →
    let firstCoefficient : Poly (n + 1) := 1 + MvPolynomial.X (endVar n)
    let c := t.certificate + embed firstCoefficient * placeholder firstUnit + placeholder lastUnit
    zeroPlaceholders c = 0 ∧ substitute clauses c = 1 ∧ linearInPlaceholders c ∧
    c.totalDegree ≤ 2 + ceilLog2 n ∧ t.gateCost + 5 ≤ 16 * n + 5 ∧
    t.coefficientMass + firstCoefficient.support.card + 1 ≤ 3 ^ (ceilLog2 n) + 3 ∧
    t.productMass clauses + (firstCoefficient * clauses firstUnit).support.card +
      (clauses lastUnit).support.card ≤ 2 * 3 ^ (ceilLog2 n) + 5

def FullStatement : Prop := GeneralClaim ∧ PositiveChainClaim

end BalancedPathExpansion


