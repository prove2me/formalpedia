-- Prove2me | Definitions.hex_86.hex_03.Def_TwoQubitBinegativity_PositivePart
-- name    : TwoQubitBinegativity_PositivePart
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:41.717268+00:00
-- url     : https://prove2.me/theorems/86030f3a-24e7-5c38-81b8-438e1259f6f2
-- title:
--   Positive part $X_+$ of a Hermitian matrix (the $P$ of Eqs. (4)-(5))
-- statement:
--   For a Hermitian complex matrix $X$ with spectral decomposition $X=\sum_i\mu_i|v_i\rangle\langle v_i|$, its **positive part** is
--   $$X_+=\sum_{\mu_i>0}\mu_i\,|v_i\rangle\langle v_i| .$$
--   For $X=\sigma^{T_B}$ this is the operator $P$ of Eq. (4): $\sigma^{T_B}=P-\lambda|\psi\rangle\langle\psi|$ with $P\ge0$ and $P|\psi\rangle=0$ when $\sigma$ is entangled, and $P=\sigma^{T_B}$ when $\sigma$ is PPT.
--
--   **Formalization Note** Defined through the continuous functional calculus as `cfc (fun x => max x 0) X`, which is the spectral formula above for Hermitian $X$ (and $0$ for a non-Hermitian argument; the mission applies it only to the Hermitian $\sigma^{T_B}$ of a state $\sigma$).
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Eqs. (4)-(5), p. 2

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

namespace TwoQubitBinegativity

/-!
# Positive part of a Hermitian matrix

Ishizaka, *Binegativity and geometry of entangled states in two qubits*,
arXiv:quant-ph/0308056v3, Eqs. (4)-(5), p. 2.

The positive part `P = X₊ = Σ_{μᵢ > 0} μᵢ |vᵢ⟩⟨vᵢ|` of a Hermitian matrix `X` (spectral
decomposition `X = Σ μᵢ |vᵢ⟩⟨vᵢ|`), written with Mathlib's continuous functional calculus as
`cfc (fun x => max x 0) X`. For the paper's `X = σ^{T_B}` (Hermitian whenever `σ` is), this is
the remainder `P` of Eq. (4): `σ^{T_B} = P − λ|ψ⟩⟨ψ|` with `P ≥ 0` and `P|ψ⟩ = 0`; for a PPT
state it is `σ^{T_B}` itself. (For a non-Hermitian argument `cfc` returns `0`; the mission only
applies `posPart` to the Hermitian matrix `σ^{T_B}`.)
-/

/-- The (spectral) positive part `X₊` of a Hermitian complex matrix `X`
(arXiv:quant-ph/0308056v3, Eqs. (4)-(5), p. 2). -/
def posPart {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => max x 0) X

end TwoQubitBinegativity


