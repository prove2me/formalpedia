-- Prove2me | Definitions.hex_fe.hex_fb.Def_Prove2MeBraunBrueggeMatching
-- name    : Prove2MeBraunBrueggeMatching
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:04:21.945488+00:00
-- url     : https://prove2.me/theorems/fefb0c60-753b-57bd-aec2-35df02869994
-- title:
--   Sharp symmetric edge polytope facet bound at fixed matching size — definitions
-- statement:
--   The symmetric edge polytope is the convex hull of the oriented edge vectors, one coordinate vector minus the other. Each facet is a maximal proper nonempty exposed face, counted once as a subset of the ambient real vector space. A matching is a finite set of graph edges with no endpoint shared by different edges.
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, refinement of Conjecture 2(3)–(4), https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Mathlib

namespace Prove2MeBraunBrueggeMatching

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

def Matching {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ E, e ∈ G.edgeSet) ∧
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ v ∈ e, v ∉ f

noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ E : Finset (Sym2 V), Matching G E ∧ E.card = m}

end Prove2MeBraunBrueggeMatching


