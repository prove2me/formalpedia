-- Prove2me | Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover
-- name    : IdentifyControl_VertexCover
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T09:09:45.812484+00:00
-- url     : https://prove2.me/theorems/9c692000-dc36-5670-a41b-d4b15116def2
-- title:
--   Vertex Cover as Set Cover with frequency two; approximability within $\rho$
-- statement:
--   Vertex Cover, and approximation algorithms for it, phrased through the published Set Cover instances.
--
--   A Vertex Cover instance, an undirected loopless multigraph $\bar G = (\bar V, \bar E)$, is the Set Cover instance whose points are the edges and whose subsets are the vertices: the subset of a vertex $v$ is the set $\delta(v)$ of edges incident with $v$. Every point then lies in exactly two of the subsets (the two ends of the edge), and covers are exactly vertex covers. Conversely, every Set Cover instance in which every point lies in exactly two of the listed subsets is of this form, with the list positions as vertices.
--
--   1. `IsGraph I`: every point of the Set Cover instance $I$ lies in exactly two of its listed subsets.
--   2. `ApproximableWithin ρ`: Vertex Cover is approximable within the ratio $\rho$ in polynomial time, in value form. That is, there are a polynomial-time computable map $A$ and a threshold $n_0$ such that on every graph with at least $n_0$ edges the output length $v$ satisfies
--   $$
--   \min_{C \text{ vertex cover}} |C| \;\le\; v \;\le\; \rho \cdot |C| \quad\text{for every vertex cover } C .
--   $$
--
--   This is the setting of the Vertex Cover hardness result used in the proof of Theorem 4.4.
--
--   **Formalization Note** The code of a graph is the incidence-matrix code `SCInstance.encode` (edges in unary, then each vertex's incidence vector), which is polynomially equivalent to an adjacency-list code. Value form and threshold follow `SetCoverThreshold.SetCover.ApproximableWithin`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12): 'Vertex Cover does not admit a (2 - eps)-approximation ... [Khot and Regev, 2008]'; value form as in SetCoverThreshold.SetCover.ApproximableWithin

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

/-!
# Vertex Cover as Set Cover with frequency two

A Vertex Cover instance, an undirected loopless multigraph `Ḡ = (V̄, Ē)`, is the Set Cover
instance whose points are the edges and whose subsets are the vertices: the subset of a vertex
`v` is the set of edges incident with `v`. Every point then lies in exactly two subsets (the two
ends of the edge), and covers are exactly vertex covers. Conversely, every Set Cover instance in
which every point lies in exactly two of the listed subsets is of this form (vertices = list
positions).
-/

namespace IdentifyControl.VC

open SetCoverThreshold.SetCover

/-- The Set Cover instance is a **graph**: every point (edge) lies in exactly two of the listed
subsets (its two ends). -/
def IsGraph (I : SCInstance) : Prop :=
  ∀ x : Fin I.n, (Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T)).card = 2

/-- A deterministic polynomial-time algorithm **approximates Vertex Cover within the ratio `ρ`**, in
value form (as `SetCoverThreshold.SetCover.ApproximableWithin`): there are a polynomial-time
computable `A : List (Option Bool) → List Unit` and a threshold `n₀` such that on every graph with
at least `n₀` edges the output length `v` satisfies: some vertex cover has at most `v` vertices,
and `v ≤ ρ · |C|` for every vertex cover `C`. -/
def ApproximableWithin (ρ : ℝ) : Prop :=
  ∃ A : List (Option Bool) → List Unit, CookPvsNP.PolyTimeComputable A ∧
    ∃ n₀ : ℕ, ∀ I : SCInstance, n₀ ≤ I.n → IsGraph I →
      (∃ C, I.IsCover C ∧ C.card ≤ (A I.encode).length) ∧
        ∀ C, I.IsCover C → ((A I.encode).length : ℝ) ≤ ρ * C.card

end IdentifyControl.VC


