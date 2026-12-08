-- Prove2me | Definitions.hex_5a.hex_40.Def_Prove2MeBraunBrueggeMinimum
-- name    : Prove2MeBraunBrueggeMinimum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:04:28.908095+00:00
-- url     : https://prove2.me/theorems/5a405599-9419-54a0-abef-2326cdf6d29a
-- title:
--   The balanced complete bipartite graph uniquely minimizes symmetric edge polytope facets — definitions
-- statement:
--   The symmetric edge polytope is the convex hull of the oriented edge vectors, one coordinate vector minus the other. Each facet is a maximal proper nonempty exposed face, counted once as a subset of the ambient real vector space. The bound uses two powers of two with the balanced part sizes.
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, Conjecture 2(3)–(4), https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Mathlib

namespace Prove2MeBraunBrueggeMinimum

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

def minimum (n : ℕ) : ℕ :=
  2^(n/2)+2^((n+1)/2)-2

end Prove2MeBraunBrueggeMinimum


