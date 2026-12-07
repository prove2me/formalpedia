-- Prove2me | Definitions.hex_c6.hex_30.Def_RGC_Signings
-- name    : RGC_Signings
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T11:28:43.191366+00:00
-- url     : https://prove2.me/theorems/c630c3d7-3f7f-598a-a759-98c35cb37e36
-- title:
--   Edge signings and signed adjacency matrices
-- statement:
--   The objects that the Bilu--Linial random process varies:
--
--   1. `RGC.IsEdgeSigning G s` says that the function $s : \mathrm{Sym2}\ \alpha \to \mathbb{Z}$ is an *edge signing* of $G$: on every edge $e$ of $G$ (an element of `G.edgeSet`, the set of unordered adjacent pairs) it takes value $1$ or $-1$. Off the edge set $s$ is unconstrained; since the domain is `Sym2 α`, the values $s\{u,v\}$ and $s\{v,u\}$ are identified, so a signing is automatically well defined on undirected edges.
--   2. `RGC.signedAdjMatrix G s` is the *signed adjacency matrix* over $\mathbb{Z}$: the entry at $(u, v)$ is $s\{u,v\}$ when $u \sim v$ in $G$ and $0$ otherwise; the diagonal is $0$ because simple graphs are loopless.
--   3. `RGC.signedAdjMatrixReal G s` is the same matrix viewed over $\mathbb{R}$, obtained by mapping each integer entry into $\mathbb{R}$; this is the matrix whose spectrum the mission bounds.
--
--   **Formalization Note.** The signing is a plain function with a predicate, not a subtype, so the existential of the goal conjecture ranges over all functions and the signing condition is a separate conjunct — nothing about the predicate is hidden in the type.
-- source:
--   Y. Bilu, N. Linial, "Lifts, discrepancy and nearly optimal spectral gap", Combinatorica 26 (2006), 495-519, https://doi.org/10.1007/s00493-006-0029-7. — the signed adjacency matrices and signings of the Bilu-Linial lift process.

import Mathlib

open scoped Classical

namespace RGC

/-- An edge signing of `G`: an assignment of `±1` to every edge. -/
def IsEdgeSigning {α : Type} (G : SimpleGraph α) (s : Sym2 α → ℤ) : Prop :=
  ∀ e ∈ G.edgeSet, s e = 1 ∨ s e = -1

/-- The signed adjacency matrix: entry `(u, v)` is `s{u, v}` when `u ~ v`, and `0` otherwise. -/
noncomputable def signedAdjMatrix {α : Type} [DecidableEq α] (G : SimpleGraph α) (s : Sym2 α → ℤ) :
    Matrix α α ℤ :=
  Matrix.of fun u v => if G.Adj u v then s (Sym2.mk u v) else 0

/-- The signed adjacency matrix viewed over `ℝ`. -/
noncomputable def signedAdjMatrixReal {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (s : Sym2 α → ℤ) : Matrix α α ℝ :=
  (signedAdjMatrix G s).map (fun n => (n : ℝ))

end RGC


