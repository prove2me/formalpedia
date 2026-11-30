-- Prove2me | Definitions.hex_65.hex_73.Def_Def_HypercubeCanonicalCoefficientsROABPObstruction
-- name    : Def_HypercubeCanonicalCoefficientsROABPObstruction
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:38:40.643196+00:00
-- url     : https://prove2.me/theorems/65737699-17bc-5d0c-b15b-f41c36c6151f
-- title:
--   Hypercube Tseitin CNF, Boolean ideal, and variable-order ROABPs
-- statement:
--   Def.lean represents each undirected t-cube edge once by its endpoint whose bit is zero at the flipped coordinate. A clause index contains a vertex and a bad assignment restricted to precisely its incident edges. It defines the clause-violation polynomial, canonical product and arbitrary Boolean-ideal coefficient tuple, and checks the degree and two formal substitutions for the displayed linear IPS source. A layered ROABP has an arbitrary permutation of the cube edges and univariate F₂ transition polynomials; its computed polynomial is the sum of all source-to-sink path products. The exact lower bound uses an integer-power equivalence. This is an open proposition, with no proof supplied.
-- source:
--   Research candidate NOTE:238, GitLab commit 5456ee03e4bb224f1579ea4b3c925967e849cbd9

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace HypercubeCanonicalCoefficientsROABPObstruction
open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Vertex (t : ℕ) := Fin t → Bool

/-- Each cube edge is represented once, by its endpoint with bit zero in
the coordinate it changes. -/
abbrev Edge (t : ℕ) := {p : Vertex t × Fin t // p.1 p.2 = false}
abbrev Poly (t : ℕ) := MvPolynomial (Edge t) F2

def otherEnd {t : ℕ} (e : Edge t) : Vertex t :=
  Function.update e.val.1 e.val.2 true

def Incident {t : ℕ} (e : Edge t) (v : Vertex t) : Prop :=
  e.val.1 = v ∨ otherEnd e = v

abbrev IncidentEdge {t : ℕ} (v : Vertex t) := {e : Edge t // Incident e v}
abbrev Pattern {t : ℕ} (v : Vertex t) := IncidentEdge v → Bool
abbrev LocalMode (t : ℕ) := Σ v : Vertex t, Pattern v

def OddCharge (t : ℕ) (c : Vertex t → F2) : Prop :=
  (∑ v : Vertex t, c v) = 1

def BadMode {t : ℕ} (c : Vertex t → F2) (p : LocalMode t) : Prop :=
  (∑ e : IncidentEdge p.1, if p.2 e then (1 : F2) else 0) ≠ c p.1

abbrev Clause {t : ℕ} (c : Vertex t → F2) :=
  {p : LocalMode t // BadMode c p}

def X {t : ℕ} (e : Edge t) : Poly t := MvPolynomial.X e
def booleanGenerator {t : ℕ} (e : Edge t) : Poly t := X e ^ 2 + X e

/-- The bad pattern is local, so every vertex has exactly one clause for
each bad assignment of its incident edges, not copies differing outside it. -/
def clauseViolation {t : ℕ} (p : LocalMode t) : Poly t :=
  ∏ e : IncidentEdge p.1, if p.2 e then X e.val else 1 + X e.val

def canonicalProduct {t : ℕ} (c : Vertex t → F2) : Poly t :=
  ∏ cl : Clause c, (1 + clauseViolation cl.val)

def BoolCertificate {t : ℕ} (c : Vertex t → F2) (Q : Edge t → Poly t) : Prop :=
  canonicalProduct c = ∑ e : Edge t, booleanGenerator e * Q e

/-- Source variables, clause placeholders, and Boolean-axiom placeholders. -/
abbrev IPSVariable {t : ℕ} (c : Vertex t → F2) :=
  Edge t ⊕ (Clause c ⊕ Edge t)
abbrev IPSPoly {t : ℕ} (c : Vertex t → F2) :=
  MvPolynomial (IPSVariable c) F2

def linearSourceIPS {t : ℕ} (c : Vertex t → F2) : IPSPoly c :=
  ∑ cl : Clause c, MvPolynomial.X (Sum.inr (Sum.inl cl))

def zeroSubstitution {t : ℕ} {c : Vertex t → F2} : IPSVariable c → Poly t
  | .inl e => X e
  | .inr _ => 0

def constraintSubstitution {t : ℕ} {c : Vertex t → F2} : IPSVariable c → Poly t
  | .inl e => X e
  | .inr (.inl cl) => clauseViolation cl.val
  | .inr (.inr e) => booleanGenerator e

def LinearSourceCorrect {t : ℕ} (c : Vertex t → F2) : Prop :=
  (linearSourceIPS c).totalDegree ≤ 1 ∧
  MvPolynomial.eval₂ MvPolynomial.C zeroSubstitution (linearSourceIPS c) = 0 ∧
  MvPolynomial.eval₂ MvPolynomial.C constraintSubstitution (linearSourceIPS c) = 1

abbrev EdgeCount (t : ℕ) := Fintype.card (Edge t)

/-- Every layer reads exactly one edge variable, in an arbitrary permutation.
Its transition labels are ordinary univariate F₂ polynomials. -/
structure ROABP (t W : ℕ) where
  order : Fin (EdgeCount t) ≃ Edge t
  transition : Fin (EdgeCount t) → Fin W → Fin W → Polynomial F2
  source : Fin W
  sink : Fin W

abbrev ROAPath (t W : ℕ) := Fin (EdgeCount t + 1) → Fin W

def pathValue {t W : ℕ} (A : ROABP t W) (p : ROAPath t W) : Poly t :=
  ∏ i : Fin (EdgeCount t),
    Polynomial.eval₂ MvPolynomial.C (X (A.order i))
      (A.transition i (p i.castSucc) (p i.succ))

def ROABPComputes {t W : ℕ} (A : ROABP t W) (q : Poly t) : Prop :=
  q = ∑ p : ROAPath t W,
    if p 0 = A.source ∧ p (Fin.last (EdgeCount t)) = A.sink then pathValue A p else 0

/-- For t≥2 and W>0, this is exactly
W ≥ 2^max(0,2^t/(4t)−3), without rounding the real exponent. -/
def WidthLowerBound (t W : ℕ) : Prop :=
  W ^ (4 * t) ≥ 2 ^ (2 ^ t - 12 * t)

def CandidateTheorem : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ c : Vertex t → F2, OddCharge t c →
    LinearSourceCorrect c ∧
    ∀ Q : Edge t → Poly t, BoolCertificate c Q →
      ∀ e : Edge t, ∀ W : ℕ, 0 < W →
        (∃ A : ROABP t W, ROABPComputes A (Q e)) → WidthLowerBound t W

end
end HypercubeCanonicalCoefficientsROABPObstruction


