-- Prove2me | Definitions.hex_47.hex_a2.Def_P06_ActualMycielskiSlotStepModel
-- name    : P06_ActualMycielskiSlotStepModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:25:03.488701+00:00
-- url     : https://prove2.me/theorems/47a20d42-22b1-549b-a1bc-94aa53422c17
-- title:
--   Finite Mycielski slot-step encoding
-- statement:
--   Ordinary countably-indexed F₂ polynomials, first-true apex guards, finite old vertex and edge/color slot indices, transformed row/edge clauses, and their native and zero-source lift expressions.
-- source:
--   P06 Mycielski actual finite-index one-step slot bridge.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace P06ActualMycielskiSlotStep

abbrev P := MvPolynomial Nat (ZMod 2)

def guardPrefix (w : Nat → P) (a : Nat) : P :=
  ∏ d ∈ Finset.range a, (1 + w d)

def apexGuard (w : Nat → P) (a : Nat) : P :=
  w a * guardPrefix w a

def apexCoverage (q : Nat) (w : Nat → P) : P :=
  ∏ a ∈ Finset.range q, (1 + w a)

def guardSum (q : Nat) (w : Nat → P) : P :=
  ∑ a ∈ Finset.range q, apexGuard w a

def composedCertificate {q : Nat} {ι : Type} [Fintype ι]
    (apexSource : P) (Q newSlot : Nat → ι → P) : P :=
  apexSource + ∑ a ∈ Finset.range q, ∑ i : ι, Q a i * newSlot a i

def recolor (x s y : P) : P := x + s * y * (1 + x)

def edgeLift (b sb bs aa x y x' y' s s' : P) : P :=
  b + (s * (1 + x)) * sb + (s' * (1 + x')) * bs +
    (y * y' * (1 + x) * (1 + x')) * aa

def rowH (s : P) (ys : List P) : P :=
  (ys.map fun y => 1 + s * y).prod

def rowJ (ys : List P) : P :=
  (ys.map fun y => 1 + y).prod

def rowK (s : P) : List P → P
  | [] => 0
  | y :: ys => y * rowJ ys + (1 + s * y) * rowK s ys

def rowCoverageLift (guard w s F K J Ax Ay E : P) : P :=
  guard * (w * Ax * (K + J) + w * s * F * Ay + s * F * J * E)

def rowOld (s : P) (pairs : List (P × P)) : P :=
  (pairs.map fun p => 1 + recolor p.1 s p.2).prod

def skipColor (a : Nat) {q : Nat} (c : Fin q) : Nat :=
  if c.val < a then c.val else c.val + 1

abbrev Slot (V E : Type) (q : Nat) := V ⊕ (E × Fin q)

def rowPairs {V : Type} (q : Nat) (x y : V → Nat → P)
    (a : Nat) (v : V) : List (P × P) :=
  List.ofFn fun c : Fin q => (x v (skipColor a c), y v (skipColor a c))

def rowBase (pairs : List (P × P)) : P :=
  (pairs.map fun p => 1 + p.1).prod

def rowShadowProduct (s : P) (pairs : List (P × P)) : P :=
  rowH s (pairs.map Prod.snd)

def rowCoverageSourceLift (pref w s : P) (pairs : List (P × P))
    (apexShadow : P) : P :=
  rowCoverageLift pref w s (rowBase pairs)
    (rowK s (pairs.map Prod.snd))
    (rowJ (pairs.map Prod.snd)) ((1 + s) * rowBase pairs)
    ((1 + apexShadow) * rowJ (pairs.map Prod.snd)) (w * apexShadow)

def oldClause {V E : Type} (q : Nat) (x y : V → Nat → P)
    (edgeLeft edgeRight : E → V) (a : Nat) : Slot V E q → P
  | Sum.inl v => rowOld (x v a) (rowPairs q x y a v)
  | Sum.inr (e, c) =>
      recolor (x (edgeLeft e) (skipColor a c)) (x (edgeLeft e) a)
          (y (edgeLeft e) (skipColor a c)) *
        recolor (x (edgeRight e) (skipColor a c)) (x (edgeRight e) a)
          (y (edgeRight e) (skipColor a c))

def newClauseLift {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (edgeLeft edgeRight : E → V)
    (pref : Nat → P) (a : Nat) : Slot V E q → P
  | Sum.inl v =>
      rowCoverageSourceLift (pref a) (w a) (x v a)
        (rowPairs q x y a v) (y v a)
  | Sum.inr (e, c) =>
      apexGuard w a * edgeLift
        (x (edgeLeft e) (skipColor a c) * x (edgeRight e) (skipColor a c))
        (y (edgeLeft e) (skipColor a c) * x (edgeRight e) (skipColor a c))
        (x (edgeLeft e) (skipColor a c) * y (edgeRight e) (skipColor a c))
        (x (edgeLeft e) a * x (edgeRight e) a)
        (x (edgeLeft e) (skipColor a c))
        (y (edgeLeft e) (skipColor a c))
        (x (edgeRight e) (skipColor a c))
        (y (edgeRight e) (skipColor a c))
        (x (edgeLeft e) a) (x (edgeRight e) a)

def zeroClauseLift {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (left right : E → V)
    (pref : Nat → P) (a : Nat) : Slot V E q → P
  | Sum.inl v =>
      rowCoverageLift (pref a) (w a) (x v a)
        (rowBase (rowPairs q x y a v))
        (rowK (x v a) ((rowPairs q x y a v).map Prod.snd))
        (rowJ ((rowPairs q x y a v).map Prod.snd)) 0 0 0
  | Sum.inr (e, c) =>
      apexGuard w a * edgeLift 0 0 0 0
        (x (left e) (skipColor a c)) (y (left e) (skipColor a c))
        (x (right e) (skipColor a c)) (y (right e) (skipColor a c))
        (x (left e) a) (x (right e) a)

end P06ActualMycielskiSlotStep
end


