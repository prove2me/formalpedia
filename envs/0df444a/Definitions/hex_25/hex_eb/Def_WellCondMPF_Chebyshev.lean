-- Prove2me | Definitions.hex_25.hex_eb.Def_WellCondMPF_Chebyshev
-- name    : WellCondMPF_Chebyshev
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:35.170642+00:00
-- url     : https://prove2.me/theorems/25ebf27b-133c-56f0-8dfe-63467bf3e615
-- title:
--   Chebyshev interpolation points $x_j^{(m)}=\sin^2(\pi(2j-1)/(4m))$ and the exponents $k''_j$, $k'_j$ (Eq. (8))
-- statement:
--   For $m\ge1$ and one-based $j$, the **Chebyshev interpolation points** are $x_j^{(m)}=\sin^2\!\big(\pi(2j-1)/(4m)\big)$, and the real exponents are $k''_j=1/\sin\!\big(\pi(2j-1)/(4m)\big)=1/\sqrt{x_j^{(m)}}$, $j\in[m]$ (Eq. (8)). The **half set** keeps the first $m$ of the $2m$ points of order $4m$: $k'_j=1/\sqrt{x_j^{(2m)}}$, $j\in[m]$.
--
--   **Formalization Note** The vectors $k''$ and $k'$ are indexed by `Fin m`; entry $q$ is the paper's index $j=q+1$.
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eq. (8) and the paragraph after Eq. (9), p. 3

import Mathlib

set_option autoImplicit false

/-!
# Chebyshev interpolation points and the exponents `k″`, `k′`

G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian simulation*,
arXiv:1907.11679v2, Eq. (8) and the paragraph after Eq. (9), p. 3. Indices are one-based as in the
paper: `j ∈ [m] = {1, …, m}`.
-/

noncomputable section

namespace WellCondMPF

/-- The Chebyshev interpolation point `x_j^{(m)} = sin²(π(2j−1)/(4m))`, `j` one-based
(arXiv:1907.11679v2, Eq. (8), p. 3). -/
def chebX (m j : ℕ) : ℝ :=
  Real.sin (Real.pi * (2 * (j : ℝ) - 1) / (4 * (m : ℝ))) ^ 2

/-- The real exponents `k″_j = 1/sin(π(2j−1)/(4m)) = 1/√(x_j^{(m)})`, `j ∈ [m]`, indexed by
`Fin m` (the entry `q` is the paper's `j = q + 1`) (arXiv:1907.11679v2, Eq. (8), p. 3). -/
def chebK (m : ℕ) : Fin m → ℝ := fun q =>
  1 / Real.sin (Real.pi * (2 * ((q : ℕ) + 1 : ℝ) - 1) / (4 * (m : ℝ)))

/-- The half set of exponents `k′_j = 1/√(x_j^{(2m)})`, `j ∈ [m]`: the first `m` of the `2m`
Chebyshev points of order `4m` (arXiv:1907.11679v2, p. 3, after Eq. (9)); the entry `q` is the
paper's `j = q + 1`. -/
def halfK (m : ℕ) : Fin m → ℝ := fun q =>
  1 / Real.sqrt (chebX (2 * m) ((q : ℕ) + 1))

end WellCondMPF


