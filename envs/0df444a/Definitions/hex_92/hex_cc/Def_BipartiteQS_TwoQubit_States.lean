-- Prove2me | Definitions.hex_92.hex_cc.Def_BipartiteQS_TwoQubit_States
-- name    : BipartiteQS_TwoQubit_States
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:00.013076+00:00
-- url     : https://prove2.me/theorems/92cc9e46-5a81-5509-a86c-61f836205dfc
-- title:
--   Density operators, the partial traces $\rho_A=\mathrm{tr}_B\rho$, $\rho_B=\mathrm{tr}_A\rho$, and "M has spectrum r" via the characteristic polynomial
-- statement:
--   - Operators on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ are matrices indexed by $d_A\times d_B$. A **density operator** is a positive semidefinite matrix of trace one.
--   - **Partial traces**: $(\rho_A)_{ij}=\sum_k\rho_{(i,k),(j,k)}$ and $(\rho_B)_{ij}=\sum_k\rho_{(k,i),(k,j)}$.
--   - **Spectrum**: $M$ has spectrum $r=(r_i)_{i\in\iota}$ when $\det(X\mathbb 1-M)=\prod_i(X-r_i)$, i.e. the eigenvalues of $M$, counted with multiplicity, are the $r_i$. For a Hermitian $M$ and nonincreasing $r$ this is "the spectrum $r_1\ge\dots\ge r_d$ of $M$".
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Preliminaries and §2.3.7, pp. x–xi, 79

import Mathlib

set_option autoImplicit false

/-!
# Density operators, partial traces and spectra (for Theorem 2.35)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Preliminaries (pp. x–xi: finite-dimensional Hilbert spaces, density
operators, reduced states) and §2.3.7, p. 79.

Conventions.
* Operators on `ℂ^{d_A} ⊗ ℂ^{d_B}` are matrices indexed by `dA × dB`; two qubits are
  `dA = dB = Fin 2`.
* A **density operator** is positive semidefinite with trace one.
* `ρ_A = tr_B ρ` and `ρ_B = tr_A ρ` are the partial traces.
* `HasSpectrum M r` says that the eigenvalues of `M`, counted with multiplicity, are the entries
  of `r`: `det(X·𝟙 − M) = ∏ᵢ (X − rᵢ)`. For a Hermitian matrix this is the spectrum with
  multiplicities; "the spectrum `r₁ ≥ … ≥ r_d`" is `HasSpectrum M r` with `r` antitone.
-/

namespace BipartiteQS.TwoQubit

open Polynomial
open scoped ComplexOrder

/-- A **density operator**: positive semidefinite with unit trace. -/
def IsDensity {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The reduced operator `ρ_A = tr_B ρ`. -/
def traceB {dA dB : Type} [Fintype dB] (ρ : Matrix (dA × dB) (dA × dB) ℂ) : Matrix dA dA ℂ :=
  fun i j => ∑ k, ρ (i, k) (j, k)

/-- The reduced operator `ρ_B = tr_A ρ`. -/
def traceA {dA dB : Type} [Fintype dA] (ρ : Matrix (dA × dB) (dA × dB) ℂ) : Matrix dB dB ℂ :=
  fun i j => ∑ k, ρ (k, i) (k, j)

/-- The eigenvalues of `M`, with multiplicity, are the entries of `r`:
`charpoly M = ∏ᵢ (X − rᵢ)`. -/
def HasSpectrum {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] (M : Matrix n n ℂ)
    (r : ι → ℝ) : Prop :=
  M.charpoly = ∏ i, (X - C ((r i : ℝ) : ℂ))

end BipartiteQS.TwoQubit


