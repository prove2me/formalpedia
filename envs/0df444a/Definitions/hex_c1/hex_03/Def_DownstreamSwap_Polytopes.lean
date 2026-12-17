-- Prove2me | Definitions.hex_c1.hex_03.Def_DownstreamSwap_Polytopes
-- name    : DownstreamSwap_Polytopes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:12.101483+00:00
-- url     : https://prove2.me/theorems/c1039ea5-4cb6-5da1-9317-18eb60c2b3d8
-- title:
--   Simplices, simple polytopes, facets and triangulations in $\mathbb R^d$
-- statement:
--   Used by Lemma 3 (p. 10) and Lemma 11 (pp. 22–23).
--
--   1. A (nondegenerate) **$d$-simplex** is the convex hull of $d+1$ affinely independent points (its vertex set).
--   2. A **polytope** here is the convex hull of a finite set with nonempty interior (bounded, full-dimensional).
--   3. A **face** of $P$ is a nonempty set $P\cap\{\langle a,x\rangle=b\}$ where $\langle a,\cdot\rangle\le b$ on $P$; a **facet** is a face whose affine span has dimension $d-1$. The **vertices** of $P$ are its extreme points.
--   4. $P$ is **simple** if every vertex lies on exactly $d$ facets.
--   5. A **triangulation** of $P$ is a finite family of $d$-simplices whose union is $P$, any two meeting in the convex hull of their common vertices (face to face), with pairwise disjoint interiors.
--
--   **Formalization Note** The facet dimension is written $\dim+1=d$ to avoid natural subtraction, and faces are nonempty, so $\emptyset$ is never a facet.
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 3 and Lemma 11, pp. 10, 22–23

import Mathlib

namespace DownstreamSwap

/-!
# Simplices, simple polytopes, facets and triangulations

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1, Lemma 3 (p. 10) and Lemma 11 with its proof
(pp. 22–23). Printed page = PDF page.

**Formalization Note.**
* A (nondegenerate) `d`-simplex in `ℝ^d` is given by its vertex set `V`: `d + 1` affinely
  independent points (`IsFullSimplex`); the simplex is `convexHull ℝ V`. Interior and boundary
  (`frontier`) are taken in `ℝ^d`.
* A polytope (`IsFullPolytope`) is the convex hull of a finite set with nonempty interior
  (bounded and full-dimensional, as a simple polytope with facets in Lemma 11 is).
* A face (`IsFace`) is a nonempty set `P ∩ {x | ⟨a, x⟩ = b}` where `⟨a, ·⟩ ≤ b` on `P` (an exposed
  face; `a = 0, b = 0` gives `P` itself). A facet is a face whose affine span has dimension
  `d − 1`, written `finrank (vectorSpan F) + 1 = d` to avoid natural subtraction; nonemptiness
  keeps `∅` from being a facet. The vertices of `P` are its extreme points.
* `facetCount P` is the number of facets (finitely many for a polytope, so `Set.ncard` is an
  honest count there). `IsSimplePolytope P`: every vertex lies on exactly `d` facets (p. 23).
* `IsTriangulation P 𝒯`: `𝒯` is a finite family of `d`-simplices whose union is `P`, any two of
  which meet in the convex hull of their common vertices (face to face), with pairwise disjoint
  interiors (implied by face-to-face, stated for readability). This is the meaning of
  "triangulated" in Lemma 11 (the pulling triangulation of p. 23 is such a family).
-/

/-- `V` is the vertex set of a nondegenerate `d`-simplex in `ℝ^d`: `d + 1` affinely independent
points. -/
def IsFullSimplex {d : ℕ} (V : Finset (Fin d → ℝ)) : Prop :=
  V.card = d + 1 ∧ AffineIndependent ℝ (fun v : V => (v : Fin d → ℝ))

/-- `P` is a bounded full-dimensional polytope: the convex hull of a finite set, with nonempty
interior. -/
def IsFullPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  (∃ V : Finset (Fin d → ℝ), P = convexHull ℝ (V : Set (Fin d → ℝ))) ∧ (interior P).Nonempty

/-- `F` is a (nonempty, exposed) face of `P`: `F = P ∩ {⟨a, ·⟩ = b}` for a valid inequality
`⟨a, ·⟩ ≤ b` of `P`. -/
def IsFace {d : ℕ} (P F : Set (Fin d → ℝ)) : Prop :=
  F.Nonempty ∧ ∃ a : Fin d → ℝ, ∃ b : ℝ, (∀ x ∈ P, ∑ i, a i * x i ≤ b) ∧
    F = {x | x ∈ P ∧ ∑ i, a i * x i = b}

/-- `F` is a facet of `P ⊆ ℝ^d`: a face of dimension `d − 1`. -/
def IsFacet {d : ℕ} (P F : Set (Fin d → ℝ)) : Prop :=
  IsFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = d

/-- The number of facets of `P`. -/
noncomputable def facetCount {d : ℕ} (P : Set (Fin d → ℝ)) : ℕ :=
  Set.ncard {F | IsFacet P F}

/-- A simple polytope in `ℝ^d`: a bounded full-dimensional polytope each of whose vertices lies on
exactly `d` facets. -/
def IsSimplePolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  IsFullPolytope P ∧ ∀ v ∈ Set.extremePoints ℝ P, Set.ncard {F | IsFacet P F ∧ v ∈ F} = d

/-- `𝒯` (a finite family of vertex sets) is a triangulation of `P` by `d`-simplices. -/
def IsTriangulation {d : ℕ} (P : Set (Fin d → ℝ)) (𝒯 : Finset (Finset (Fin d → ℝ))) : Prop :=
  (∀ V ∈ 𝒯, IsFullSimplex V) ∧
  (⋃ V ∈ 𝒯, convexHull ℝ (V : Set (Fin d → ℝ))) = P ∧
  (∀ V ∈ 𝒯, ∀ W ∈ 𝒯, convexHull ℝ (V : Set (Fin d → ℝ)) ∩ convexHull ℝ (W : Set (Fin d → ℝ)) =
      convexHull ℝ ((V ∩ W : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) ∧
  (∀ V ∈ 𝒯, ∀ W ∈ 𝒯, V ≠ W →
      Disjoint (interior (convexHull ℝ (V : Set (Fin d → ℝ))))
        (interior (convexHull ℝ (W : Set (Fin d → ℝ)))))

end DownstreamSwap


