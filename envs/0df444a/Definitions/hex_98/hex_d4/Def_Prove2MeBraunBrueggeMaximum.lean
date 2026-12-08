-- Prove2me | Definitions.hex_98.hex_d4.Def_Prove2MeBraunBrueggeMaximum
-- name    : Prove2MeBraunBrueggeMaximum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:04:10.146384+00:00
-- url     : https://prove2.me/theorems/98d4fecc-f33e-5d5a-95e5-e134faeac1a4
-- title:
--   Maximum symmetric edge polytope facets among all bicyclic graphs — definitions
-- statement:
--   The symmetric edge polytope is the convex hull of the oriented edge vectors, one coordinate vector minus the other. Each facet is a maximal proper nonempty exposed face, counted once as a subset of the ambient real vector space. The benchmark is the product of the two balanced odd cycle factors, multiplied by two when the total edge count is odd. At n=4 it evaluates to twelve.
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, Definition 12 and Conjectures 13 and 32, https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Mathlib

namespace Prove2MeBraunBrueggeMaximum

open scoped BigOperators

noncomputable def edgeVector {V : Type*} (u v : V) : V → ℝ := by
  classical
  exact Pi.single u 1 - Pi.single v 1

noncomputable def polytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def IsFacet {V : Type*} (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (polytope G) F ∧ F.Nonempty ∧ F ≠ polytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (polytope G) S →
      S ≠ polytope G → F ⊆ S → F = S

noncomputable def facetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {F // IsFacet G F}

def oddFactor (a : ℕ) : ℕ :=
  a*(a-1).choose ((a-1)/2)

def benchmark (l : ℕ) : ℕ :=
  let evenLength := l-l%2
  let x := 2*((evenLength-2)/4)+1
  let y := evenLength-x
  2^(l-evenLength)*oddFactor x*oddFactor y

end Prove2MeBraunBrueggeMaximum


