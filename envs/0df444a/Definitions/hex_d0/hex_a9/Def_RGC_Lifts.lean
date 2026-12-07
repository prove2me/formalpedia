-- Prove2me | Definitions.hex_d0.hex_a9.Def_RGC_Lifts
-- name    : RGC_Lifts
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T11:28:54.295528+00:00
-- url     : https://prove2.me/theorems/d0a9fb32-9bf1-5697-b95b-602c58facb6c
-- title:
--   The signed 2-lift of a graph and its adjacency matrix
-- statement:
--   One step of the Bilu--Linial random lift process. `RGC.twoLiftAdjMatrix G s` is the adjacency matrix of the *2-lift* of $G$ associated with an edge signing $s$:
--
--   - the vertex set is $\alpha \times \mathrm{Bool}$, two copies (layers) of the vertex set of $G$;
--   - the copy $(u, b)$ is adjacent to the copy $(w, c)$ along the edge $uw$ exactly when $u \sim w$ in $G$ and the layer parity agrees with the edge sign: $b = c$ if $s\{u,w\} = 1$, and $b \neq c$ if $s\{u,w\} = -1$.
--
--   The matrix is a $2n \times 2n$ symmetric $\{0,1\}$-matrix over $\mathbb{Z}$. Its spectral split — old eigenvalues (functions constant on fibres) and new eigenvalues (functions antisymmetric on fibres, identified with the signed adjacency matrix) — is Milestone 4 of the mission.
-- source:
--   Y. Bilu, N. Linial, "Lifts, discrepancy and nearly optimal spectral gap", Combinatorica 26 (2006), 495-519, https://doi.org/10.1007/s00493-006-0029-7. — the 2-lifts of a graph along a signing, the elementary step of the Bilu-Linial construction.

import Mathlib

open scoped Classical

namespace RGC

/-- The adjacency matrix of the 2-lift of `G` associated with a signing `s`: vertices are
`α × Bool`, and the copy `(u, b)` is adjacent to the copy `(w, c)` along the edge `uw` iff
the layer parity agrees with the edge sign. -/
noncomputable def twoLiftAdjMatrix {α : Type} [DecidableEq α] (G : SimpleGraph α) (s : Sym2 α → ℤ) :
    Matrix (α × Bool) (α × Bool) ℤ :=
  Matrix.of fun p q =>
    let (u, b) := p
    let (w, c) := q
    if G.Adj u w ∧ ((b = c) ↔ (s (Sym2.mk u w) = 1)) then 1 else 0

end RGC


