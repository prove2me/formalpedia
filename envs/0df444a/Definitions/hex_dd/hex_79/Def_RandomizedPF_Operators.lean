-- Prove2me | Definitions.hex_dd.hex_79.Def_RandomizedPF_Operators
-- name    : RandomizedPF_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:09.654039+00:00
-- url     : https://prove2.me/theorems/dd7986e3-f19d-5e91-82ce-28f0fedcc016
-- title:
--   Spectral norm, $\Lambda=\max_j\|H_j\|$, and unitary channels $\rho\mapsto U\rho U^\dagger$
-- statement:
--   Operators act on a finite-dimensional Hilbert space $\mathcal H\cong\mathbb C^n$ and are given by their matrices.
--
--   - The **spectral norm** $\|X\|$ is the largest singular value of $X$, i.e. the operator norm of $X$ on the Euclidean space $\mathbb C^n$.
--   - For summands $H_1,\dots,H_L$, $\Lambda:=\max_j\|H_j\|$; it is written as the supremum over the finite index set, which is the maximum for $L\ge1$ and $0$ for an empty family.
--   - A matrix $U$ is associated with the map $\mathcal U=\operatorname{Ad}U:\rho\mapsto U\rho U^\dagger$; for unitary $U$ this is the unitary channel of the paper.
--
--   The diamond norm (14) is the published `RandomDimReduction.Channel.diamond` (unhalved, reference system of the input dimension).
-- source:
--   A. M. Childs, A. Ostrander, Y. Su, Faster quantum simulation by randomization, arXiv:1805.08385v2, p. 5 (spectral norm, Eq. (14)), p. 2 (Λ), p. 3 and Lemma 1 p. 5 (unitary channels)

import Mathlib

set_option autoImplicit false

/-!
# Spectral norm, the norm bound Λ, and unitary channels

Childs, Ostrander, Su, *Faster quantum simulation by randomization*, arXiv:1805.08385v2,
p. 5 (spectral norm), p. 1–2 (`Λ := max_j ‖H_j‖`), p. 3 and Lemma 1 p. 5 (unitary channels).

Operators act on a finite-dimensional Hilbert space `ℋ ≅ ℂ^n`, `n` a finite basis type, and
are represented by their matrices `Matrix n n ℂ`.

* `specNorm X = ‖X‖`, the spectral norm (largest singular value): the operator norm of `X`
  acting on the Euclidean space `ℂ^n`.
* `maxNorm H = Λ = max_j ‖H_j‖` for a family `H : Fin L → Matrix n n ℂ`, written as the real
  supremum over the finite index set; it is the maximum for `L ≥ 1`, and `0` when there are no
  summands (`L = 0`).
* `unitaryChannel U = Ad U : ρ ↦ U ρ U†`, the (complex-linear) map associated with a matrix `U`;
  for a unitary `U` it is the unitary channel of the paper.
-/

noncomputable section

open scoped Matrix

namespace RandomizedPF

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Spectral norm `‖X‖` (largest singular value): the operator norm of `X` as a continuous linear
map of the Euclidean space `ℂ^n`. -/
def specNorm (X : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖

/-- `Λ := max_j ‖H_j‖` (spectral norms), as the supremum over the finite index set `Fin L`:
the maximum when `L ≥ 1`, and `0` for an empty family. -/
def maxNorm {L : ℕ} (H : Fin L → Matrix n n ℂ) : ℝ :=
  ⨆ j : Fin L, specNorm (H j)

/-- The map `Ad U : ρ ↦ U ρ U†` on `n × n` complex matrices, as a `ℂ`-linear map; for a unitary
`U` this is the unitary quantum channel associated with `U`. -/
def unitaryChannel (U : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (LinearMap.mulRight ℂ Uᴴ).comp (LinearMap.mulLeft ℂ U)

example (U ρ : Matrix n n ℂ) : unitaryChannel U ρ = U * ρ * Uᴴ := rfl

end RandomizedPF


