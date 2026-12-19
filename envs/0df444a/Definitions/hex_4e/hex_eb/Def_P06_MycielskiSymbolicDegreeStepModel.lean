-- Prove2me | Definitions.hex_4e.hex_eb.Def_P06_MycielskiSymbolicDegreeStepModel
-- name    : P06_MycielskiSymbolicDegreeStepModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:04:37.564858+00:00
-- url     : https://prove2.me/theorems/4eebc7a2-17aa-56f3-a05d-0f1d1eeed5e4
-- title:
--   Source-parametric Mycielski clause composition
-- statement:
--   Imports the published finite-index Mycielski one-step model and defines separate row and edge source channels, zero and native channel assignments, and their composed polynomial.
-- source:
--   One-step degree refinement of the public actual Mycielski guarded source composition.

import Definitions.hex_47.hex_a2.Def_P06_ActualMycielskiSlotStepModel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

noncomputable section
namespace Mycielski.SymbolicDegreeStep

open P06ActualMycielskiSlotStep

/-- Separate source polynomials for each chart. They may be independent
variables before specializing them to the actual graph clauses. -/
structure Sources (V E : Type) (q : Nat) where
  rowBase : Nat → V → P
  rowShadow : Nat → V → P
  rowApex : Nat → V → P
  edgeBase : Nat → E → Fin q → P
  edgeShadowBase : Nat → E → Fin q → P
  edgeBaseShadow : Nat → E → Fin q → P
  edgeApex : Nat → E → Fin q → P

def Sources.Linear {V E : Type} {q : Nat} (s : Sources V E q) : Prop :=
  (∀ a v, (s.rowBase a v).totalDegree ≤ 1) ∧
  (∀ a v, (s.rowShadow a v).totalDegree ≤ 1) ∧
  (∀ a v, (s.rowApex a v).totalDegree ≤ 1) ∧
  (∀ a e c, (s.edgeBase a e c).totalDegree ≤ 1) ∧
  (∀ a e c, (s.edgeShadowBase a e c).totalDegree ≤ 1) ∧
  (∀ a e c, (s.edgeBaseShadow a e c).totalDegree ≤ 1) ∧
  (∀ a e c, (s.edgeApex a e c).totalDegree ≤ 1)

def symbolicClauseLift {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (left right : E → V)
    (src : Sources V E q) (a : Nat) : Slot V E q → P
  | .inl v =>
      let pairs := rowPairs q x y a v
      rowCoverageLift (guardPrefix w a) (w a) (x v a)
        (rowBase pairs) (rowK (x v a) (pairs.map Prod.snd))
        (rowJ (pairs.map Prod.snd)) (src.rowBase a v)
        (src.rowShadow a v) (src.rowApex a v)
  | .inr (e, c) =>
      apexGuard w a * edgeLift (src.edgeBase a e c)
        (src.edgeShadowBase a e c) (src.edgeBaseShadow a e c)
        (src.edgeApex a e c) (x (left e) (skipColor a c))
        (y (left e) (skipColor a c)) (x (right e) (skipColor a c))
        (y (right e) (skipColor a c)) (x (left e) a) (x (right e) a)

def nativeSources {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (left right : E → V) : Sources V E q where
  rowBase := fun a v => (1 + x v a) * rowBase (rowPairs q x y a v)
  rowShadow := fun a v => (1 + y v a) * rowJ ((rowPairs q x y a v).map Prod.snd)
  rowApex := fun a v => w a * y v a
  edgeBase := fun a e c => x (left e) (skipColor a c) * x (right e) (skipColor a c)
  edgeShadowBase := fun a e c => y (left e) (skipColor a c) * x (right e) (skipColor a c)
  edgeBaseShadow := fun a e c => x (left e) (skipColor a c) * y (right e) (skipColor a c)
  edgeApex := fun a e _ => x (left e) a * x (right e) a

def zeroSources {V E : Type} (q : Nat) : Sources V E q where
  rowBase := fun _ _ => 0
  rowShadow := fun _ _ => 0
  rowApex := fun _ _ => 0
  edgeBase := fun _ _ _ => 0
  edgeShadowBase := fun _ _ _ => 0
  edgeBaseShadow := fun _ _ _ => 0
  edgeApex := fun _ _ _ => 0

def symbolicCertificate {V E : Type} [Fintype V] [Fintype E]
    (q : Nat) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q) (apexSource : P)
    (Q : Nat → Slot V E q → P) : P :=
  composedCertificate (q := q + 1) apexSource Q
    (symbolicClauseLift q w x y left right src)

end Mycielski.SymbolicDegreeStep
end


