-- Prove2me | Definitions.hex_f7.hex_c9.Def_Prove2MeConvexTilingSideAverages
-- name    : Prove2MeConvexTilingSideAverages
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:26.774104+00:00
-- url     : https://prove2.me/theorems/f7c97841-1435-522e-a7d4-1d19a977fe87
-- title:
--   Lángi–Wang lower and upper circular side averages for convex tilings — definitions
-- statement:
--   Tiles are compact convex sets covering the Euclidean plane with disjoint interiors and the stated inradius and circumradius bounds. The average counts only tiles wholly in the observation disk. Geometric sides are counted by their extreme vertices, whose finiteness is part of the theorem.
-- source:
--   Lángi and Wang, The Honeycomb Conjecture in Normed Planes and an Alpha-Convex Variant of a Theorem of Dowker, journal Question 5.1, arXiv v4 Question 5.6, https://arxiv.org/pdf/2406.10622v4

import Mathlib

namespace Prove2MeConvexTilingSideAverages

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def sideCount (K : Set Plane) : ℕ := Nat.card (K.extremePoints ℝ)

structure Tiling (lam mu : ℝ) where
  tiles : ℕ → Set Plane
  compact : ∀ i, IsCompact (tiles i)
  convex : ∀ i, Convex ℝ (tiles i)
  cover : ∀ x : Plane, ∃ i, x ∈ tiles i
  disjointInteriors : ∀ i j, i ≠ j → Disjoint (interior (tiles i)) (interior (tiles j))
  boundedEccentricity : ∀ i, ∃ (a b : Plane) (r : ℝ), lam ≤ r ∧
    Metric.closedBall a r ⊆ tiles i ∧
    tiles i ⊆ Metric.closedBall b (mu * r)

noncomputable def meanSides {lam mu : ℝ} (T : Tiling lam mu) (R : ℝ) : ℝ := by
  classical
  let I := {i : ℕ | T.tiles i ⊆ Metric.closedBall 0 R}
  exact if h : I.Finite then
    (∑ i ∈ h.toFinset, (sideCount (T.tiles i) : ℝ)) / h.toFinset.card
  else 0

end Prove2MeConvexTilingSideAverages


