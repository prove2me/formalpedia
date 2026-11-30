-- Prove2me | Definitions.hex_b9.hex_27.Def_T69P06DirectedPathDegree
-- name    : T69P06DirectedPathDegree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:23:54.266441+00:00
-- url     : https://prove2.me/theorems/b9271376-1cf9-5051-8c58-91a1d086f30c
-- title:
--   Formal arbitrary-field IPS encoding of the directed path contradiction
-- statement:
--   Def.lean defines the original variables and distinct source, each edge, sink, and Boolean-axiom placeholders in one polynomial ring. It gives the un-squared axioms, genuine polynomial substitution, both IPS identities, the joint total-degree target, and binary arithmetic formula circuits with explicit gate/depth measures. The open theorem states both the exact minimum and asymptotic size/depth for a single optimal-degree witness.
-- source:
--   P06 candidate events P06:148, P06:136 and P06:138; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

noncomputable section
namespace DirectedPathIPSSourceDegree

/-- Original variables and one distinct placeholder for each source, path edge,
terminal unit, and Boolean axiom. -/
inductive Var (n : ℕ)
  | input (i : Fin n)
  | source
  | edge (i : Fin (n - 1))
  | sink
  | booleanAxiom (i : Fin n)
  deriving DecidableEq

abbrev Poly (K : Type*) [CommRing K] (n : ℕ) := MvPolynomial (Var n) K

def inputX {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) : Poly K n :=
  MvPolynomial.X (.input i)

def sourceConstraint {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) : Poly K n :=
  1 - inputX (⟨0, hn⟩ : Fin n)

def edgeConstraint {K : Type*} [CommRing K] {n : ℕ}
    (i : Fin (n - 1)) : Poly K n :=
  inputX ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
    (1 - inputX ⟨i.val + 1, by omega⟩)

def sinkConstraint {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) : Poly K n :=
  inputX ⟨n - 1, by omega⟩

def booleanConstraint {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) : Poly K n :=
  inputX i ^ 2 - inputX i

def inputSubstitution {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) :
    Var n → Poly K n
  | .input i => inputX i
  | .source => sourceConstraint hn
  | .edge i => edgeConstraint i
  | .sink => sinkConstraint hn
  | .booleanAxiom i => booleanConstraint i

def zeroPlaceholderSubstitution {K : Type*} [CommRing K] {n : ℕ} :
    Var n → Poly K n
  | .input i => inputX i
  | .source | .edge _ | .sink | .booleanAxiom _ => 0

/-- IPS identities are checked as formal polynomial identities, with the source
polynomial jointly involving original variables and all axiom placeholders. -/
def IsRefutation {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    (C : Poly K n) : Prop :=
  MvPolynomial.eval₂ MvPolynomial.C zeroPlaceholderSubstitution C = 0 ∧
  MvPolynomial.eval₂ MvPolynomial.C (inputSubstitution hn) C = 1

/-- Arithmetic formula circuits are a (possibly sharing-free) circuit model;
addition and multiplication are binary gates and variables/constants are leaves. -/
inductive Circuit (K : Type*) (n : ℕ)
  | variable (v : Var n)
  | constant (c : K)
  | add (left right : Circuit K n)
  | mul (left right : Circuit K n)

def Circuit.eval {K : Type*} [CommRing K] {n : ℕ} : Circuit K n → Poly K n
  | .variable v => MvPolynomial.X v
  | .constant c => MvPolynomial.C c
  | .add l r => l.eval + r.eval
  | .mul l r => l.eval * r.eval

def Circuit.gates {K : Type*} {n : ℕ} : Circuit K n → ℕ
  | .variable _ | .constant _ => 0
  | .add l r | .mul l r => 1 + l.gates + r.gates

def Circuit.depth {K : Type*} {n : ℕ} : Circuit K n → ℕ
  | .variable _ | .constant _ => 0
  | .add l r | .mul l r => 1 + max l.depth r.depth

/-- The exact degree claimed by the source theorem:
ceil(log₂(n+3)) - 1 = floor(log₂(n+2)). -/
def targetDegree (n : ℕ) : ℕ := Nat.log 2 (n + 2)

def HasExactMinimumDegree {K : Type*} [CommRing K] (n : ℕ) (hn : 0 < n) : Prop :=
  (∃ C : Poly K n, IsRefutation hn C ∧ C.totalDegree = targetDegree n) ∧
  ∀ C : Poly K n, IsRefutation hn C → targetDegree n ≤ C.totalDegree

/-- The efficient witness is the very same certificate as the degree-optimal
one. Bounds are made explicit as the usual uniform Θ(n) gate and Θ(log n)
depth estimates, using floor(log₂ n) as the logarithm measure. -/
def HasSimultaneouslyOptimalEfficientWitness {K : Type*} [Field K] : Prop :=
  ∃ a b c d N : ℕ, 0 < a ∧ 0 < c ∧
    ∀ n : ℕ, N ≤ n → (hn : 2 ≤ n) →
      ∃ C : Circuit K n,
        IsRefutation (K := K) (n := n)
          (Nat.lt_of_lt_of_le (show 0 < 2 from by decide) hn)
          C.eval ∧
        C.eval.totalDegree = targetDegree n ∧
        a * n ≤ C.gates ∧ C.gates ≤ b * n ∧
        c * Nat.log 2 n ≤ C.depth ∧ C.depth ≤ d * Nat.log 2 n

/-- Full open target: over every field, the fixed un-squared directed path
contradiction has the exact joint source degree, and one degree-optimal
certificate simultaneously has linear binary-gate count and logarithmic depth. -/
def MainTheorem : Prop :=
(∀ (K : Type*) [Field K], ∀ n : ℕ, ∀ hn : 0 < n,
    HasExactMinimumDegree (K := K) n hn) ∧
  ∀ (K : Type*) [Field K], HasSimultaneouslyOptimalEfficientWitness (K := K)

end DirectedPathIPSSourceDegree
end


