-- Prove2me | Definitions.hex_1c.hex_41.Def_ReachableResidueReductionOnSupport
-- name    : ReachableResidueReductionOnSupport
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:19:51.683129+00:00
-- url     : https://prove2.me/theorems/1c41fe09-b390-5ef1-89b2-38c58e0a17e0
-- title:
--   Explicit layered ROABP and reachable-support residue filtering
-- statement:
--   A finite-width n-layer ordered algebraic branching program with edge polynomials, source and sink, complete vertex-sequence paths, formal path-sum coefficients, path-based reachable exponents, weighted residue predicates, and a reduced predicate constructed from reachable support.
-- source:
--   MIG:f2-pit.md; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace Full
open Classical
noncomputable section

abbrev F2 := ZMod 2

/-- An explicit n-layer, width-W ROABP. Each layer reads its own variable;
its edge labels are univariate polynomials over F₂. The n=0 case has one
vertex position, no edges, and is a scalar source-to-sink computation. -/
structure LayeredROABP (n W : ℕ) where
  edge : Fin n → Fin W → Fin W → Polynomial F2
  source : Fin W
  sink : Fin W

/-- A complete sequence of n+1 vertices, including the source and sink.
For n=0 this is a single vertex. -/
abbrev ROAPath (n W : ℕ) := Fin (n + 1) → Fin W

def isSourceSinkPath {n W : ℕ} (A : LayeredROABP n W) (p : ROAPath n W) : Prop :=
  p 0 = A.source ∧ p (Fin.last n) = A.sink

def pathCoefficientAt {n W : ℕ} (A : LayeredROABP n W)
    (p : ROAPath n W) (e : Fin n → ℕ) : F2 :=
  ∏ i : Fin n, (A.edge i (p i.castSucc) (p i.succ)).coeff (e i)

/-- Reachability means precisely that a source-sink path contributes a nonzero
coefficient to the given exponent vector in every layer. -/
def reachableExponent {n W : ℕ} (A : LayeredROABP n W) (e : Fin n → ℕ) : Prop :=
  ∃ p : ROAPath n W, isSourceSinkPath A p ∧ pathCoefficientAt A p e ≠ 0

/-- Formal coefficient at an exponent: sum path products over all source-sink
vertex sequences. This includes cancellations between distinct paths. -/
def formalCoefficient {n W : ℕ} (A : LayeredROABP n W) (e : Fin n → ℕ) : F2 :=
  ∑ p : ROAPath n W,
    if isSourceSinkPath A p then pathCoefficientAt A p e else 0

def weightedResidue {n : ℕ} (weights : Fin n → ℕ) (q : ℕ)
    (e : Fin n → ℕ) : ZMod q :=
  ∑ i : Fin n, (weights i : ZMod q) * (e i : ZMod q)

def residueAccepts {n q : ℕ} (weights : Fin n → ℕ)
    (accept : Finset (ZMod q)) (e : Fin n → ℕ) : Prop :=
  weightedResidue weights q e ∈ accept

/-- Reachable-support reduction predicate: select a d-residue if some actually
reachable exponent in that class is accepted by the original modulus-m predicate. -/
def reducedAccepts {n W : ℕ} (A : LayeredROABP n W) (weights : Fin n → ℕ)
    (d m : ℕ) (acceptM : Finset (ZMod m)) (r : ZMod d) : Prop :=
  ∃ e : Fin n → ℕ, reachableExponent A e ∧
    weightedResidue weights d e = r ∧ residueAccepts weights acceptM e

def reachableClassConsistent {n W : ℕ} (A : LayeredROABP n W)
    (weights : Fin n → ℕ) (d m : ℕ) (acceptM : Finset (ZMod m)) : Prop :=
  ∀ e f : Fin n → ℕ, reachableExponent A e → reachableExponent A f →
    weightedResidue weights d e = weightedResidue weights d f →
    (residueAccepts weights acceptM e ↔ residueAccepts weights acceptM f)

def filteredFormalCoefficient {n W q : ℕ} (A : LayeredROABP n W)
    (weights : Fin n → ℕ) (accept : Finset (ZMod q)) (e : Fin n → ℕ) : F2 :=
  if residueAccepts weights accept e then formalCoefficient A e else 0

/-- Complete open theorem: if d divides m and the original decision is consistent
on reachable support within each d-class, the constructed d-filter gives the same
formal coefficient at every exponent. No condition is imposed on empty classes. -/
def ReachableResidueReductionStatement : Prop :=
  ∀ (n W : ℕ) (A : LayeredROABP n W) (weights : Fin n → ℕ)
    (d m : ℕ) (acceptM : Finset (ZMod m)),
    0 < d → 0 < m → d ∣ m →
    reachableClassConsistent A weights d m acceptM →
    ∀ e : Fin n → ℕ,
      filteredFormalCoefficient A weights acceptM e =
        if reducedAccepts A weights d m acceptM (weightedResidue weights d e)
        then formalCoefficient A e else 0

end
end Full


