-- Prove2me | Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic
-- name    : EisertEntQIT_Asymptotic_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:30.628175+00:00
-- url     : https://prove2.me/theorems/e2473b8e-8ad7-5cfb-b7ce-3285c04cff68
-- title:
--   n-fold tensor products and tensor powers on H^{⊗n} with Alice holding all her copies
-- statement:
--   A bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is a complex matrix indexed by $a\times b$ (Alice first; the book's $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ is $a=b=\mathrm{Fin}\,N$). On $\mathcal H^{\otimes n}$ the bipartite cut is Alice's $n$ systems versus Bob's $n$ systems (§2.2.5, Fig. 2.1, p. 31), so $\mathcal H^{\otimes n}$ is indexed by $(\mathrm{Fin}\,n\to a)\times(\mathrm{Fin}\,n\to b)$.
--
--   * `tensFamily ω` is $\omega_1\otimes\dots\otimes\omega_n$ for bipartite operators $\omega_i$, with entries $\prod_i(\omega_i)_{(x_i,y_i),(x'_i,y'_i)}$;
--   * `nCopy n σ` is $\sigma^{\otimes n}$ (all $\omega_i=\sigma$);
--   * `vecPow n ψ` is $|\psi\rangle^{\otimes n}$, with entries $\prod_i\psi_{(x_i,y_i)}$, so that $|\psi^{\otimes n}\rangle\langle\psi^{\otimes n}|=(|\psi\rangle\langle\psi|)^{\otimes n}$.
--
--   For $n=0$ these are the $1\times1$ identity and the constant vector $1$.
--
--   **Formalization Note** Partial traces, partial transpose, separable and PPT states, pure states, unit vectors, $\sigma\otimes\rho$ across the cut (`tensorAcross`) and the trace norm are the shared definitions `EisertEntQIT.ModifiedREE.Basic` and `EisertEntQIT.Negativity.Basic`, imported here.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (2.48)–(2.49), Fig. 2.1, p. 31

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

open scoped ComplexOrder

/-!
# `n`-fold tensor products and tensor powers on `H^{⊗n}` with Alice holding all her copies
# (Eisert, *Entanglement in Quantum Information Theory*, §2.2.5)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

A bipartite operator on `H_A ⊗ H_B` is a complex matrix indexed by `a × b`, Alice's index first;
`a`, `b` are finite types (the book's `H = ℂ^N ⊗ ℂ^N` is `a = b = Fin N`). States are the published
`WildeQIT.IsDensityOperator` (positive semidefinite, trace one; p. 8, PDF 18). Partial traces,
partial transpose, separable and PPT states, pure states and the trace norm are the shared modules
`EisertEntQIT.ModifiedREE.Basic` and `EisertEntQIT.Negativity.Basic`.

On `H^{⊗n}` the bipartite cut is Alice's `n` systems versus Bob's `n` systems (§2.2.5, Fig. 2.1,
p. 31): `H^{⊗n}` is indexed by `(Fin n → a) × (Fin n → b)`, a pair of Alice's `n` indices and Bob's
`n` indices.
-/

namespace EisertEntQIT.Asymptotic

open Matrix WildeQIT

variable {a b : Type} [Fintype a] [Fintype b]

/-- The tensor product `ω_1 ⊗ ⋯ ⊗ ω_n` of `n` bipartite operators on `H^{⊗n}`, regrouped so that
Alice holds the `n` copies of `H_A` and Bob the `n` copies of `H_B`:
`(⊗_i ω_i)_{(x,y),(x',y')} = ∏_i (ω_i)_{(x_i,y_i),(x'_i,y'_i)}`. -/
def tensFamily {n : ℕ} (ω : Fin n → Matrix (a × b) (a × b) ℂ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun x y => ∏ i, ω i (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- `σ^{⊗n}`, the state of `n` copies of `σ` (§2.2.5, p. 31, PDF 41), with Alice holding her `n`
systems and Bob his. For `n = 0` it is the `1 × 1` identity. -/
def nCopy (n : ℕ) (σ : Matrix (a × b) (a × b) ℂ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  tensFamily (fun _ : Fin n => σ)

/-- `|ψ⟩^{⊗n} ∈ H^{⊗n}` for `|ψ⟩ ∈ H_A ⊗ H_B`, regrouped as for `nCopy`:
`(ψ^{⊗n})_{(x,y)} = ∏_i ψ_{(x_i, y_i)}`; so `pureState (vecPow n ψ) = (|ψ⟩⟨ψ|)^{⊗n}`. -/
def vecPow (n : ℕ) (ψ : a × b → ℂ) : (Fin n → a) × (Fin n → b) → ℂ :=
  fun x => ∏ i, ψ (x.1 i, x.2 i)

end EisertEntQIT.Asymptotic


