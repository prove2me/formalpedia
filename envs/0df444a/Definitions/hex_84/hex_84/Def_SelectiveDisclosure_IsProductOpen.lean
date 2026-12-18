-- Prove2me | Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen
-- name    : SelectiveDisclosure_IsProductOpen
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:17.639981+00:00
-- url     : https://prove2.me/theorems/8484e25b-9cb6-5e49-a911-ac5fc229ddda
-- title:
--   Product topology on type distributions Δ(ℕ), the uniform distribution on {0, …, n}, degenerate type distributions
-- statement:
--   A set $U\subseteq\Delta(\mathbb N)$ is open in the **product topology** if $U=\{p:(p(t))_{t\in\mathbb N}\in O\}$ for an open $O\subseteq\mathbb R^{\mathbb N}$ (pointwise topology). `uniformUpTo n` is the uniform distribution on $\{0,1,\dots,n\}$. $p$ is **degenerate** if it is a point mass.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Theorem 1, p. 10 (PDF 11); Lemma 1, p. 10 (PDF 11); Appendix D, p. 25 (PDF 26); Proposition 1, p. 9 (PDF 10)

import Mathlib

namespace SelectiveDisclosure

/-- A set `U ⊆ Δ(ℕ)` of type distributions is open in the product topology (arXiv:2601.05914v1,
Theorem 1, p. 10, PDF 11; Appendix D, p. 25, PDF 26): `Δ(ℕ)` carries the subspace topology of
`ℝ^ℕ` with the product (pointwise) topology, via `p ↦ (p(t))_{t ∈ ℕ}`. -/
def IsProductOpen (U : Set (PMF ℕ)) : Prop :=
  ∃ O : Set (ℕ → ℝ), IsOpen O ∧ ∀ q : PMF ℕ, q ∈ U ↔ (fun n => (q n).toReal) ∈ O

/-- The uniform distribution on `{0, 1, …, n}` (Lemma 1, p. 10, PDF 11). -/
noncomputable def uniformUpTo (n : ℕ) : PMF ℕ := (PMF.uniformOfFintype (Fin (n + 1))).map Fin.val

/-- A degenerate type distribution: a point mass on some type (Proposition 1, p. 9, PDF 10). -/
def IsDegenerate (q : PMF ℕ) : Prop := ∃ n, q = PMF.pure n

end SelectiveDisclosure


