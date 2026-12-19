-- Prove2me | Definitions.hex_ac.hex_47.Def_P06_AffineModeMergeModel
-- name    : P06_AffineModeMergeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T23:13:09.930669+00:00
-- url     : https://prove2.me/theorems/ac47860b-1519-5c09-92d9-f170ced73468
-- title:
--   Finite F₂ affine cosets, cardinality covers, and ordinary lift identities
-- statement:
--   Finite indexed families of pairwise-disjoint regions inside a finite container; affine cosets of subspaces over ZMod 2; additive specialization and zero-slot maps for ordinary weighted lifts; and a concrete four-line configuration in F₂³.
-- source:
--   research-archive/math-seats/general-cnf-bridge/events/20261218T133940Z.md; research-archive/math-seats/general-cnf-bridge/events/20261218T134940Z.md; branch a34278afbe58

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Span.Basic

namespace AffineModeMerge

abbrev Point := Fin 3 → ZMod 2

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def point (a b c : Bool) : Point := fun i =>
  if i = 0 then bit a else if i = 1 then bit b else bit c

def line (a b : Point) : Finset Point := {a, b}

def p000 := point false false false
def p001 := point false false true
def p010 := point false true false
def p100 := point true false false
def p011 := point false true true
def p110 := point true true false
def p101 := point true false true
def p111 := point true true true

def L₁ := line p000 p001
def L₂ := line p010 p100
def L₃ := line p011 p110
def L₄ := line p101 p111
def fourLines (i : Fin 4) : Finset Point :=
  if i = 0 then L₁ else if i = 1 then L₂ else if i = 2 then L₃ else L₄

def Affine (s : Finset Point) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y + z ∈ s
/-- The affine coset `a + V`, represented by its displacement submodule. -/
def affineCoset {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (V : Submodule (ZMod 2) E) : Set E :=
  {x | x - a ∈ V}

/-- Nonempty sets closed under the characteristic-two affine operation. -/
def AffineSet {E : Type} [AddCommGroup E] (s : Set E) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y + z ∈ s
/-- The complete collection of local affine-mode facts in this package. -/
def Statement : Prop :=
  (∀ {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (regions : Fin k → Finset α) (container : Finset α)
    (_hsub : ∀ i, regions i ⊆ container)
    (_hdisj : ∀ i j, i ≠ j → Disjoint (regions i) (regions j)),
    (Finset.univ.biUnion regions = container ↔
      (∑ i, (regions i).card) = container.card)) ∧
  (∀ {ι R : Type} [Fintype ι] [Semiring R]
    (specialize zeroSlot : R →+ R) (weights lifts : ι → R) (q : R)
    (_hs : ∀ i, specialize (lifts i) = weights i * q)
    (_hz : ∀ i, zeroSlot (lifts i) = 0),
    specialize (∑ i, lifts i) = (∑ i, weights i) * q ∧
      zeroSlot (∑ i, lifts i) = 0) ∧
  (∀ {E : Type} [AddCommGroup E] [Module (ZMod 2) E] (a b : E)
    (V : Submodule (ZMod 2) E),
    affineCoset a V ∪ affineCoset b V =
      affineCoset a (V ⊔ Submodule.span (ZMod 2) ({b - a} : Set E)) ∧
    AffineSet (affineCoset a V ∪ affineCoset b V)) ∧
  ((Finset.univ.biUnion fourLines = (Finset.univ : Finset Point)) ∧
    (¬ Affine (L₁ ∪ L₂) ∧ ¬ Affine (L₁ ∪ L₃) ∧ ¬ Affine (L₁ ∪ L₄) ∧
      ¬ Affine (L₂ ∪ L₃) ∧ ¬ Affine (L₂ ∪ L₄) ∧ ¬ Affine (L₃ ∪ L₄)) ∧
    (p000 + p001 ≠ p010 + p100 ∧ p000 + p001 ≠ p011 + p110 ∧
      p000 + p001 ≠ p101 + p111 ∧ p010 + p100 ≠ p011 + p110 ∧
      p010 + p100 ≠ p101 + p111 ∧ p011 + p110 ≠ p101 + p111))

end AffineModeMerge


