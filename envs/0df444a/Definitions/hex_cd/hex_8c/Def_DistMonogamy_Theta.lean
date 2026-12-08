-- Prove2me | Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta
-- name    : DistMonogamy_Theta
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:43.414118+00:00
-- url     : https://prove2.me/theorems/cd8cd442-a14e-5d9b-8386-1997a12f1eb9
-- title:
--   µ-orthonormal representations, the µ-approximate Lovász theta function $\vartheta_\mu(G)$ (Eq. (2)), $\lambda_{\max}$, $\lambda_{\min}$ and the Kneser graph $KG_{n,k}$
-- statement:
--   Let $G=(V,E)$ be a finite simple graph.
--
--   - A **µ-orthonormal representation** (µ-OR) of $G$ assigns a unit vector $|v_i\rangle\in\mathbb C^m$ (for some integer $m$) to each vertex $i\in V$ such that $|\langle v_i|v_j\rangle|\le\mu$ whenever $\{i,j\}\in E$. A **handle** is a unit vector $|\psi\rangle\in\mathbb C^m$.
--   - The **µ-approximate Lovász theta function** is $\vartheta_\mu(G)=\max\sum_{i\in V}|\langle\psi|v_i\rangle|^2$ over all $m$, all µ-ORs in $\mathbb C^m$ and all handles (Eq. (2)); $\vartheta(G):=\vartheta_0(G)$ is the Lovász theta function.
--   - $\lambda_{\max}(M)$ and $\lambda_{\min}(M)$ are the largest and the smallest eigenvalue of a Hermitian matrix $M$.
--   - The **Kneser graph** $KG_{n,k}$ has the $k$-subsets of $[n]$ as vertices, two of them adjacent iff they are disjoint.
--
--   **Formalization Note** $\vartheta_\mu(G)$ is the supremum (`sSup`) of the set of values $\sum_i|\langle\psi|v_i\rangle|^2$. That set is nonempty for every $\mu\ge0$ (take $m=|V|+1$, $v_i$ distinct standard basis vectors and $\psi$ another one) and bounded by $|V|$, so `sSup` is the true supremum; that it is attained (the printed "max") is part of Lemma 13. `lambdaMax`/`lambdaMin` are the max/min of Mathlib's eigenvalues for a Hermitian matrix and $0$ otherwise (they are only applied to Hermitian matrices: PSD matrices and real adjacency matrices). The Kneser graph's vertices are `{S : Finset (Fin n) // S.card = k}` ($[n]$ is $\{0,\dots,n-1\}$), and adjacency is "distinct and disjoint" (`SimpleGraph.fromRel`), which is "disjoint" for $k\ge1$.
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Eq. (2) and the Kneser graph, p. 2; λ_max, λ_min, adjacency matrix and regular graphs, pp. 7–8

import Mathlib

set_option autoImplicit false

open Matrix

/-!
The µ-approximate Lovász theta function, extreme eigenvalues and the Kneser graph
(Ahmed–Smith, arXiv:2607.08591v2, Eq. (2) and the Kneser graph, p. 2; λ_max, λ_min, p. 7).

A µ-orthonormal representation (µ-OR) of a graph `G = (V, E)` assigns a unit vector
`|v_i⟩ ∈ ℂ^m` (some `m`) to every vertex with `|⟨v_i|v_j⟩| ≤ µ` whenever `{i,j} ∈ E`; a handle is
a unit vector `|ψ⟩ ∈ ℂ^m`. `ϑ_µ(G)` is the maximum of `∑_{i ∈ V} |⟨ψ|v_i⟩|²` over all `m`,
µ-ORs and handles, formalized as the supremum of the set of these values (the set is nonempty
and bounded by `|V|`, so the supremum is a genuine one; attainment is the content of
Lemma 13). `ϑ(G) := ϑ_0(G)`.
-/

namespace DistMonogamy

/-- `v` is a µ-orthonormal representation of `G` in `ℂ^m`: unit vectors with
`|⟨v_i|v_j⟩| ≤ µ` for every edge `{i,j}`. -/
def IsMuOR {V : Type*} (G : SimpleGraph V) (μ : ℝ) {m : ℕ} (v : V → EuclideanSpace ℂ (Fin m)) :
    Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ i j, G.Adj i j → ‖inner ℂ (v i) (v j)‖ ≤ μ

/-- The values `∑_{i ∈ V} |⟨ψ|v_i⟩|²` over all dimensions `m`, µ-ORs `v` in `ℂ^m` and unit
handles `ψ ∈ ℂ^m` (the objective of Eq. (2)). -/
def thetaValues {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : Set ℝ :=
  {t | ∃ (m : ℕ) (v : V → EuclideanSpace ℂ (Fin m)) (ψ : EuclideanSpace ℂ (Fin m)),
    IsMuOR G μ v ∧ ‖ψ‖ = 1 ∧ t = ∑ i, ‖inner ℂ ψ (v i)‖ ^ 2}

/-- The µ-approximate Lovász theta function `ϑ_µ(G)` of Eq. (2) (as a supremum). -/
noncomputable def theta {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : ℝ :=
  sSup (thetaValues G μ)

/-- The largest eigenvalue `λ_max` of a Hermitian matrix (defined as `0` for a non-Hermitian
matrix, where it is never used, and for the empty index type). -/
noncomputable def lambdaMax {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) : ℝ :=
  if h : M.IsHermitian then ⨆ i, h.eigenvalues i else 0

/-- The smallest eigenvalue `λ_min` of a Hermitian matrix (defined as `0` for a non-Hermitian
matrix, where it is never used, and for the empty index type). -/
noncomputable def lambdaMin {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) : ℝ :=
  if h : M.IsHermitian then ⨅ i, h.eigenvalues i else 0

/-- The Kneser graph `KG_{n,k}`: vertices are the `k`-subsets of `[n]`, two of them adjacent
iff they are disjoint (and distinct, which is automatic for `k ≥ 1`). -/
def kneser (n k : ℕ) : SimpleGraph {S : Finset (Fin n) // S.card = k} :=
  SimpleGraph.fromRel (fun S T => Disjoint S.1 T.1)

end DistMonogamy


