-- Prove2me | Definitions.hex_54.hex_30.Def_CoupledMinMaxHardness_Hausdorff
-- name    : CoupledMinMaxHardness_Hausdorff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:49.628985+00:00
-- url     : https://prove2.me/theorems/543095c4-f52e-535a-9190-a5595a595668
-- title:
--   Definition D.1 — Euclidean Hausdorff distance and Hausdorff-Lipschitz correspondences
-- statement:
--   For $A,B\subseteq\mathbb R^d$, $d_H(A,B)=\max\{\sup_{a\in A}\inf_{b\in B}\|a-b\|,\ \sup_{b\in B}\inf_{a\in A}\|b-a\|\}\in[0,\infty]$ (Definition D.1, p. 35), the Euclidean Hausdorff distance (Mathlib's `Metric.hausdorffEDist` in `EuclideanSpace ℝ (Fin d)`; it is $\infty$ when exactly one set is empty).
--
--   A correspondence $Q:\mathbb R^d\rightrightarrows\mathbb R^d$ is **$K$-Lipschitz in the Hausdorff metric on $D$** if $d_H(Q(z),Q(z'))\le K\|z-z'\|$ for all $z,z'\in D$.
-- source:
--   arXiv:2411.03248v3, Definition D.1, p. 35

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- The **Hausdorff distance** of two subsets of `ℝ^d` for the Euclidean distance (Bernasconi,
Castiglioni, Celli and Farina, arXiv:2411.03248v3, Definition D.1, p. 35:
`d_H(A, B) := max {sup_{a∈A} inf_{b∈B} d(a, b), sup_{b∈B} inf_{a∈A} d(b, a)}`), valued in
`[0, ∞]`. It is Mathlib's `Metric.hausdorffEDist` of the two sets in `EuclideanSpace ℝ (Fin d)`;
it is `∞` when exactly one of the sets is empty or when the sets are at unbounded distance. -/
noncomputable def hausdorffDist2 {d : ℕ} (S T : Set (Fin d → ℝ)) : ENNReal :=
  Metric.hausdorffEDist ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' S)
    ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' T)

/-- A correspondence `Q : ℝ^d ⇒ ℝ^d` is **`K`-Lipschitz in the Hausdorff metric** on a domain `D`
(Definition D.1, p. 35: `d_H(Q(z), Q(z′)) ≤ K · d(z, z′)`), with the Euclidean distance on both
sides. -/
def HausdorffLipschitzOn {d : ℕ} (Q : (Fin d → ℝ) → Set (Fin d → ℝ)) (K : ℝ)
    (D : Set (Fin d → ℝ)) : Prop :=
  ∀ z ∈ D, ∀ z' ∈ D, hausdorffDist2 (Q z) (Q z') ≤ ENNReal.ofReal (K * nrm (z - z'))

end CoupledMinMaxHardness


