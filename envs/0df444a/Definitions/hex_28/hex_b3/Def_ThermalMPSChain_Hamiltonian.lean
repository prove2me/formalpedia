-- Prove2me | Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
-- name    : ThermalMPSChain_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:50.993425+00:00
-- url     : https://prove2.me/theorems/28b38430-f3ed-5c6a-a24f-9ac20f90788b
-- title:
--   Geometrically K-local Hamiltonians on the line, H₁, H − H₁, H_[1,ℓ], H_[a,n], Gibbs state, β̃
-- statement:
--   (pp. 3, 13) A geometrically $K$-local Hamiltonian on an open chain of $n$ qubits: $K\ge2$, terms $H_j$, $j=1,\dots,n-K+1$ (none when $n<K$), each supported on $\{j,\dots,j+K-1\}$ with $\|H_j\|\le1$, and $H=\sum_{j=1}^{n-K+1}H_j$ Hermitian. The individual $H_j$ are not assumed Hermitian.
--
--   - $H_1$: the terms that contain the first site (the single term $j=1$; $0$ when there is no term); $H-H_1$ the remaining terms.
--   - $H_{[1,\ell]}=\sum_{j=1}^{\ell-K+1}H_j$ (existing terms only; $=H$ for $\ell\ge n$); $H_{[a,n]}=\sum_{j=a}^{n-K+1}H_j$.
--   - $e^{-\beta A}$ is the matrix exponential; the Gibbs state is $g_\beta=e^{-\beta H}/\operatorname{tr}e^{-\beta H}$, $\beta\ge0$ (Eq. (2)).
--   - $\tilde\beta=\max\{1,\beta\}$.
--
--   **Formalization Note** The terms are indexed by the paper's labels $j\in\{1,\dots,n+1-K\}$ (natural-number subtraction, so the index set is empty when $n<K$); values at other labels are never used.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Eq. (2), p. 3; Section 5.1, p. 13; Lemma 8.4, p. 21

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace ThermalMPSChain

open Classical

/-- A geometrically `K`-local Hamiltonian on an open chain of `n` qubits (pp. 3, 13):
`H = ∑_{j=1}^{n-K+1} H_j` with `K ≥ 2`, each term `H_j` supported on the sites
`{j, j+1, …, j+K-1}` with `‖H_j‖ ≤ 1`, and `H` Hermitian. The terms are indexed by the paper's
labels `j ∈ {1, …, n+1-K}` (no term when `n < K`); values of `term` at other labels are never used.
The individual terms are not assumed Hermitian (the paper does not assume it). -/
structure KLocalLine (n K : ℕ) where
  /-- The local terms `H_j`, `j = 1, …, n - K + 1`. -/
  term : ℕ → Op n
  two_le : 2 ≤ K
  supported : ∀ j ∈ Finset.Icc 1 (n + 1 - K), IsSupportedOn (term j) (siteSet n j (j + K - 1))
  norm_le : ∀ j ∈ Finset.Icc 1 (n + 1 - K), opNorm (term j) ≤ 1
  hermitian : (∑ j ∈ Finset.Icc 1 (n + 1 - K), term j).IsHermitian

namespace KLocalLine

variable {n K : ℕ}

/-- The Hamiltonian `H = ∑_{j=1}^{n-K+1} H_j`. -/
def ham (H : KLocalLine n K) : Op n := ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.term j

/-- `H₁`: the terms that contain the first site (on the line, the single term `j = 1`; `0` when the
chain has no term). -/
def hamFirst (H : KLocalLine n K) : Op n :=
  ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)), H.term j

/-- `H − H₁`: the Hamiltonian with the terms acting on the first qubit removed. -/
def hamRest (H : KLocalLine n K) : Op n := H.ham - H.hamFirst

/-- `H_{[1,ℓ]} = ∑_{j=1}^{ℓ-K+1} H_j` (the existing terms supported in `[ℓ]`; `= H` for `ℓ ≥ n`).
The condition `j ≤ ℓ - K + 1` is written `j + K ≤ ℓ + 1`. -/
def hamPrefix (H : KLocalLine n K) (ℓ : ℕ) : Op n :=
  ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ ℓ + 1), H.term j

/-- `H_{[a,n]} = ∑_{j=a}^{n-K+1} H_j` (the terms supported in `[a, n]`). -/
def hamFrom (H : KLocalLine n K) (a : ℕ) : Op n :=
  ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => a ≤ j), H.term j

end KLocalLine

/-- The unnormalized Gibbs operator `e^{-βA}` (matrix exponential). -/
def expNeg {n : ℕ} (β : ℝ) (A : Op n) : Op n := NormedSpace.exp ((-(β : ℂ)) • A)

/-- The Gibbs state `g_β = e^{-βH} / tr e^{-βH}` (Eq. (2)). -/
def gibbs {n K : ℕ} (H : KLocalLine n K) (β : ℝ) : Op n :=
  (Matrix.trace (expNeg β H.ham))⁻¹ • expNeg β H.ham

/-- `β̃ = max{1, β}` (p. 3). -/
def betaTilde (β : ℝ) : ℝ := max 1 β

end ThermalMPSChain


