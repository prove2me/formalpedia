-- Prove2me | Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials
-- name    : OptLindbladSim_Polynomials
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:11.674178+00:00
-- url     : https://prove2.me/theorems/16a456fe-9c73-5923-a832-9077ecff4c66
-- title:
--   g_N, p, F_q, Q_q, the coefficients e_k and λ_N, the constant C_0 = 165888e and η_q
-- statement:
--   In $\mathbb R[\zeta]$: $g_N=N^{-1}\sum_{k<N}\zeta^k$, $p=\zeta^2(1+\zeta^2)$, $F_q=(p/2)^{2q}$ (77), $Q_q=F_q\,g_{12q}=\sum_ke_k\zeta^k$ (79), $\lambda_N=N(e_{N-1}-e_N)$ for $N\ge1$ (81). $C_0=20736\cdot8e=165888e$, the constant chosen in the proof of Proposition 6.2 (p. 58), and $\eta_q=\sqrt\tau\,(C_0\tau/q)^q$ (p. 31).
--
--   **Formalization Note** The paper's $C_0$ is "a universal constant"; the proof fixes $C_0\ge20736C$ with $C=8e$. This mission uses the value $165888e$ in every item that names $C_0$.
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Sections 5-7, (77), (79), (81), pp. 24, 26, 31; Appendix A, p. 58

import Mathlib

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Sections 5-7, pp. 24, 26, 31, and Appendix A, p. 58:
the averaging polynomials `g_N`, `p`, `F_q`, `Q_q`, the coefficients `e_k`, `λ_N`, the constant
`C_0` and `η_q`.

**Formalization Note** Polynomials have real coefficients and are evaluated at matrices with
`Polynomial.aeval`. `e_k` is the `k`-th coefficient of `Q_q` (zero above the degree); for `N ≥ 1`,
`λ_N = N(e_{N−1} − e_N)` as in (81) (`e_{−1}` is never used for `N ≥ 1`). `C_0 = 20736 · 8e =
165888e` is the choice made in the proof of Proposition 6.2 (p. 58: "with C = 8e … choose
C_0 ≥ 20736C"), the one constant shared by Propositions 6.2, 6.4, A.3, Lemma 7.2 and `η_q`.
-/

set_option autoImplicit false
noncomputable section

namespace OptLindbladSim

open Polynomial

/-- `g_N(ζ) = N^{-1} Σ_{k<N} ζ^k` (p. 24). -/
def gPoly (N : ℕ) : ℝ[X] := C ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, X ^ k

/-- `p(ζ) = ζ²(1 + ζ²)` (77). -/
def pPoly : ℝ[X] := X ^ 2 * (1 + X ^ 2)

/-- `F_q = (p/2)^{2q}` (77). -/
def FPoly (q : ℕ) : ℝ[X] := (C (1 / 2 : ℝ) * pPoly) ^ (2 * q)

/-- `Q_q = F_q g_{12q}` (79). -/
def QPoly (q : ℕ) : ℝ[X] := FPoly q * gPoly (12 * q)

/-- `e_k`, the monomial coefficients of `Q_q` (79). -/
def eCoef (q k : ℕ) : ℝ := (QPoly q).coeff k

/-- `λ_N = N(e_{N−1} − e_N)` (81), for `N ≥ 1`. -/
def lamCoef (q N : ℕ) : ℝ := (N : ℝ) * (eCoef q (N - 1) - eCoef q N)

/-- `C_0 = 165888 e` (p. 58). -/
def C0 : ℝ := 165888 * Real.exp 1

/-- `η_q = √τ (C_0 τ / q)^q` (p. 31). -/
def etaQ (τ : ℝ) (q : ℕ) : ℝ := Real.sqrt τ * (C0 * τ / q) ^ q

end OptLindbladSim


