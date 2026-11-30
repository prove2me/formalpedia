-- Prove2me | Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees
-- name    : MarkovScatteringPlanar_WordPlanarTrees
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:13:53.422343+00:00
-- url     : https://prove2.me/theorems/45af170f-c88d-4f7e-8aff-fbd0ec3d73cf
-- title:
--   Planar scattering definitions and support in WordPlanarTrees
-- statement:
--   Defines labeled planar binary trees on a finite gap interval, their reciprocal channel weights, and the independently enumerated tree amplitude.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordPlanarTrees.lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Relation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

/-- A rooted plane full binary tree. Tips represent external legs, and each
binary junction carries the gap that separates the two ordered branches. -/
inductive Tree (m : ℕ)
  | tip
  | node (gap : Fin m) (left right : Tree m)
  deriving DecidableEq

variable {m : ℕ}

/-- The set of gaps at the binary junctions of a subtree. -/
def Tree.gaps : Tree m → Finset (Fin m)
  | .tip => ∅
  | .node a L R => insert a (L.gaps ∪ R.gaps)

/-- A tree is planar and in order on the given gaps when its node splits
the gaps between the left and right child. -/
def OrderedOn : Tree m → Finset (Fin m) → Prop
  | .tip, S => S = ∅
  | .node a L R, S => a ∈ S ∧ OrderedOn L (left S a) ∧ OrderedOn R (right S a)

def nodeAt (a : Fin m) : Tree m × Tree m ↪ Tree m where
  toFun p := .node a p.1 p.2
  inj' := by
    rintro ⟨L₁, R₁⟩ ⟨L₂, R₂⟩ h
    cases h
    rfl

/-- Enumerate planar trees by choosing the root gap and independently constructing
both children. The finite set consists of labelled trees, each included once. -/
def trees (S : Finset (Fin m)) : Finset (Tree m) :=
  if S.Nonempty then
    S.attach.biUnion fun a =>
      ((trees (left S a.val)) ×ˢ (trees (right S a.val))).map (nodeAt a.val)
  else {Tree.tip}
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (left_ssubset a.property)
  · exact Finset.card_lt_card (right_ssubset a.property)

/-- The root count is omitted. A subtree includes its own incoming propagator
and all internal propagators further below it. -/
def branchWeight {K : Type*} [Field K] (D : Finset (Fin m) → K) : Tree m → K
  | .tip => 1
  | .node a L R =>
    (D (Tree.node a L R).gaps)⁻¹ * branchWeight D L * branchWeight D R

/-- The full tree has no propagator above its root. -/
def diagramWeight {K : Type*} [Field K] (D : Finset (Fin m) → K) : Tree m → K
  | .tip => 1
  | .node _ L R => branchWeight D L * branchWeight D R

/-- Each planar cubic tree contributes one product of its internal inverse
propagators, expressed through its rooted planar binary tree. -/
def amplitude {K : Type*} [Field K] (D : Finset (Fin m) → K) (S : Finset (Fin m)) : K :=
  ∑ T ∈ trees S, diagramWeight D T

section Sum

variable {K : Type*} [Field K]

/-- The sum for an attached branch includes a propagator at its own root. -/
def branchSum (D : Finset (Fin m) → K) (S : Finset (Fin m)) : K :=
  ∑ T ∈ trees S, branchWeight D T

end Sum

end MarkovScattering.WordPlanarTrees


