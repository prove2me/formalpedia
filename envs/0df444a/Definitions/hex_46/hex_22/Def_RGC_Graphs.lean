-- Prove2me | Definitions.hex_46.hex_22.Def_RGC_Graphs
-- name    : RGC_Graphs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T11:27:09.807261+00:00
-- url     : https://prove2.me/theorems/4622f633-9ffb-5517-a133-f202d6a363b9
-- title:
--   Ramanujan graphs: the bound $2\sqrt{d-1}$, the Ramanujan property, and the non-trivial spectral radius
-- statement:
--   The spectral framework for the mission, for finite simple graphs:
--
--   1. `RGC.ramanujanBound d` is the *Ramanujan bound*: the real number $2\sqrt{d-1}$, twice the spectral radius of the infinite $(d-1)$-regular tree, the universal cover of every $d$-regular graph.
--   2. `RGC.IsRamanujanGraph d G` says that the finite $d$-regular simple graph $G$ is *Ramanujan*: every eigenvalue $z$ of the adjacency matrix $G.\mathrm{adjMatrix}\ \mathbb{R}$ is either trivial, $|z| = d$, or satisfies $|z| \le 2\sqrt{d-1}$. Both alternatives are required to be tested, so trivial eigenvalues never disqualify a graph and no hypothesis is hidden in the disjunction.
--   3. `RGC.nontrivialSpectralRadius d G` is the largest absolute value $|z|$ of an eigenvalue of the adjacency matrix with $|z| \neq d$, taken as a supremum in $\mathbb{R}$; it is the quantity that the Alon--Boppana theorem bounds from below.
--
--   **Formalization Note.** Spectra are taken over $\mathbb{R}$ through `spectrum ℝ (G.adjMatrix ℝ)` for a `[Fintype α]` vertex type, with adjacency decidability supplied classically (`open scoped Classical`), so no statement carries a `DecidableRel` side condition. The supremum convention: an empty set of non-trivial eigenvalues (e.g. a graph with no eigenvalue of magnitude different from $d$) yields $0$.
-- source:
--   N. Alon, "Eigenvalues and expanders", Combinatorica 6 (1986), 83-96, https://doi.org/10.1007/BF02579166; A. Nilli, "On the second eigenvalue of graphs", Discrete Mathematics 91 (1991), 207-210, https://doi.org/10.1016/0012-365X(91)90212-8.A. Lubotzky, R. Phillips, P. Sarnak, "Ramanujan graphs", Combinatorica 8 (1988), 261-277, https://doi.org/10.1007/BF02126799. — the Alon-Boppana bound and the Ramanujan graphs reaching it.

import Mathlib

open scoped Classical

namespace RGC

/-- The Alon--Boppana spectral bound `2 * sqrt(d - 1)` for `d`-regular graphs. -/
noncomputable def ramanujanBound (d : ℕ) : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)

/-- A `d`-regular simple graph on a finite vertex type is Ramanujan if every eigenvalue `z`
of its adjacency matrix is trivial (`|z| = d`) or satisfies `|z| ≤ 2 * sqrt(d - 1)`. -/
def IsRamanujanGraph (d : ℕ) {α : Type} [Fintype α] (G : SimpleGraph α) : Prop :=
  ∀ z ∈ spectrum ℝ (G.adjMatrix ℝ),
    |z| = (d : ℝ) ∨ |z| ≤ ramanujanBound d

/-- The largest absolute value of a non-trivial eigenvalue (one with `|z| ≠ d`) of the
adjacency matrix of a `d`-regular graph. -/
noncomputable def nontrivialSpectralRadius (d : ℕ) {α : Type} [Fintype α]
    (G : SimpleGraph α) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ spectrum ℝ (G.adjMatrix ℝ), r = |z| ∧ |z| ≠ (d : ℝ)}

end RGC


