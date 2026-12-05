-- Prove2me | Definitions.hex_6f.hex_5b.Def_CamposSpherePacking_candidateConflictNeighbors
-- name    : CamposSpherePacking_candidateConflictNeighbors
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T11:56:23.663868+00:00
-- url     : https://prove2.me/theorems/6f5b760c-5e59-58a8-961b-bf1217129d73
-- title:
--   Candidate conflict neighbors
-- statement:
--   For a finite set of points in $\mathbb{R}^d$, a radius parameter $r$, and a point $x$, this definition returns the members $y$ of the finite set satisfying $y\ne x$ and $\operatorname{dist}(x,y)\le 2r$.
-- source:
--   Campos, Jenssen, Michelen, and Sahasrabudhe, “A new lower bound for sphere packing,” arXiv:2312.10026, Lemma 2.1, https://arxiv.org/abs/2312.10026

import Mathlib
noncomputable section
namespace CamposSpherePacking
/-- Other points of a finite candidate set within distance `2*r` of `x`. -/
def candidateConflictNeighbors {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact X.filter (fun y => y ≠ x ∧ dist x y ≤ 2 * r)
end CamposSpherePacking


