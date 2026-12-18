-- Prove2me | Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
-- name    : CoupledMinMaxHardness_Geometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:55.824473+00:00
-- url     : https://prove2.me/theorems/1bc3a6a8-3f14-5822-9032-2778548e6238
-- title:
--   Section 2 — the cube, Euclidean norm, inner product, infinity norm and Euclidean projection
-- statement:
--   Vectors of $\mathbb R^d$ are functions $\mathrm{Fin}\,d\to\mathbb R$. The cube is $[0,1]^d$; $\langle u,v\rangle=\sum_i u_iv_i$; the Euclidean norm is $\|u\|=(\sum_i u_i^2)^{1/2}$ ("we use the symbol $\|\cdot\|$ to denote the Euclidean norm", p. 8) and $\|(u,v)\|=(\sum_i u_i^2+\sum_i v_i^2)^{1/2}$ for a pair; $\|u\|_\infty=\max_i|u_i|$.
--
--   $p$ is a **projection** of $v$ onto $S$ when $p\in S$ and $\|v-p\|\le\|v-q\|$ for all $q\in S$. $\Pi_S(v)$ is that point; for a nonempty closed convex set it exists and is unique. On a set without a nearest point, $\Pi_S(v)$ is set to $v$; every projection of the paper is onto a nonempty closed convex set, so this value is never used.
-- source:
--   arXiv:2411.03248v3, Section 2, p. 8; Lemma C.1, p. 29

import Mathlib

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-! Euclidean conventions of Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3,
Section 2, p. 8: "we use the symbol ∥·∥ to denote the Euclidean norm". Vectors of `ℝ^d` are functions
`Fin d → ℝ`; since Mathlib's norm on `Fin d → ℝ` is the sup norm, the Euclidean norm and the inner
product are written out explicitly. -/

/-- The hypercube `[0,1]^d`. -/
def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc 0 1

/-- The inner product `uᵀv`. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- The Euclidean norm `∥u∥ = (∑ᵢ uᵢ²)^{1/2}`. -/
noncomputable def nrm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, u i ^ 2)

/-- The Euclidean norm `∥(u, v)∥` of a pair, i.e. of the concatenated vector of `ℝ^{2d}`. -/
noncomputable def nrm2 {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, u i ^ 2 + ∑ i, v i ^ 2)

/-- The infinity norm `∥u∥∞ = maxᵢ |uᵢ|` (Mathlib's norm on `Fin d → ℝ`; `0` when `d = 0`). -/
noncomputable def infNorm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ‖u‖

/-- `p` is a Euclidean projection of `v` onto `S`: a point of `S` nearest to `v`. -/
def IsProj {d : ℕ} (S : Set (Fin d → ℝ)) (v p : Fin d → ℝ) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, nrm (v - p) ≤ nrm (v - q)

/-- The Euclidean projection `Π_S(v)`. For a nonempty closed convex `S` the nearest point exists and
is unique, so this is the projection; on a set without nearest point it returns `v` (never used:
every projection of the paper is onto a nonempty closed convex set). -/
noncomputable def proj {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact if h : ∃ p, IsProj S v p then h.choose else v

end CoupledMinMaxHardness


