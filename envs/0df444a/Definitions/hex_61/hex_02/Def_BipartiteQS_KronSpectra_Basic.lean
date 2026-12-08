-- Prove2me | Definitions.hex_61.hex_02.Def_BipartiteQS_KronSpectra_Basic
-- name    : BipartiteQS_KronSpectra_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:20:10.325661+00:00
-- url     : https://prove2.me/theorems/61026613-9c90-5f0d-a2cd-b0b9a150b802
-- title:
--   Admissible spectral triples $\mathrm{CLS}$ and normalised nonvanishing Kronecker triples $\mathrm{Kron}$ (with the shared Kronecker coefficient $g_{\mu\nu\lambda}$)
-- statement:
--   All Hilbert spaces are finite-dimensional; $\mathcal H_A\otimes\mathcal H_B=\mathbb C^m\otimes\mathbb C^n$. A Young frame $\lambda\vdash(k,d)$ has $k$ boxes and at most $d$ rows; $\bar\lambda=\lambda/k\in\mathbb R^d$ (padded with zeros). $\operatorname{Spec}\rho$ is the vector of eigenvalues of a density operator $\rho$ in nonincreasing order; $\rho_A=\operatorname{Tr}_B\rho_{AB}$, $\rho_B=\operatorname{Tr}_A\rho_{AB}$, and $\operatorname{Spec}\rho_{AB}\in\mathbb R^{mn}$.
--
--   * **Kronecker coefficient** ((2.8), p. 36): for frames $\mu,\nu,\lambda$ with the same number $k$ of boxes, $g_{\mu\nu\lambda}$ is the multiplicity of the irreducible $S_k$-representation $V_\lambda$ in $V_\mu\otimes V_\nu$, computed as the dimension of the space of linear maps $A:V_\mu\otimes V_\nu\to V_\lambda$ with $A\circ(V_\mu(\pi)\otimes V_\nu(\pi))=V_\lambda(\pi)\circ A$ for all $\pi\in S_k$.
--   * **Spectral triples**: points $(r^A,r^B,r^{AB})\in\mathbb R^m\times\mathbb R^n\times\mathbb R^{mn}$ (the thesis's $\mathbb R^{m+n+mn}$).
--   * **Admissible spectral triple** (Problem 1, p. 30): there is a density operator $\rho_{AB}$ on $\mathbb C^m\otimes\mathbb C^n$ with $\operatorname{Spec}\rho_A=r^A$, $\operatorname{Spec}\rho_B=r^B$, $\operatorname{Spec}\rho_{AB}=r^{AB}$. $\mathrm{CLS}$ is the set of admissible spectral triples (p. 50, p. 71).
--   * $\mathrm{Kron}$ (p. 50, p. 71) is the set of normalised triples $(\bar\mu,\bar\nu,\bar\lambda)$ with $\mu\vdash(k,m)$, $\nu\vdash(k,n)$, $\lambda\vdash(k,mn)$, $k\ge1$, and $g_{\mu\nu\lambda}\neq0$.
--
--   **Formalization Note** The Specht modules are the published `QAlgorithms.Schur.spechtSpace`/`spechtRepresentation`; the multiplicity equals the dimension of the intertwiner space by Schur's lemma (Theorem 2.6, p. 35). $\bar\lambda$ and "$r=\operatorname{Spec}\rho$" are the published `KWSpectrum.Estimator.youngFrac` and `IsSpectrumOf`. $\rho_{AB}$ is read on $\mathbb C^{mn}$ through `finProdFinEquiv`. $\mathrm{Kron}$ requires $k\ge1$ because the normalisation $\lambda/k$ is undefined at $k=0$. The coefficient $g_{\mu\nu\lambda}$ is not restated here: it is the series' shared definition `BipartiteQS.SpectraKron.kron` (module `BipartiteQS.SpectraKron.Basic`), which this module imports; this module adds spectral triples, admissibility, $\mathrm{CLS}$ and $\mathrm{Kron}$.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, (2.8), p. 36; Problem 1, p. 30; pp. 50, 71–72

import Mathlib
import Definitions.hex_ef.hex_da.Def_KWSpectrum_Estimator_Model
import Definitions.hex_f5.hex_05.Def_QAlgorithms_Defs_SpechtModules
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

set_option autoImplicit false

/-!
# The admissible spectral triples `CLS` and the normalised nonvanishing Kronecker triples `Kron`
(the Kronecker coefficient `g_{µνλ}` is the shared `BipartiteQS.SpectraKron.kron`)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: (2.8), p. 36 (Kronecker coefficient); Problem 1, p. 30 (admissible
spectral triples); p. 50 and pp. 71–72 (`CLS`, `Kron`).

Conventions (thesis, pp. x, 10, 46, 50).
* Hilbert spaces are `ℂ^d`; `H_A ⊗ H_B = ℂ^m ⊗ ℂ^n` is indexed by `Fin m × Fin n`, and
  `ρ_AB` is read on `ℂ^{mn}` through `finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)`.
* Young frames `λ ⊢ (k, d)` (`k` boxes, at most `d` rows) are the published
  `QAlgorithms.Schur.Partition d k`; `λ̄ = λ / k ∈ ℝ^d` (rows padded with zeros) is the published
  `KWSpectrum.Estimator.youngFrac`.
* "`r = Spec ρ`" (ρ a density operator, `r` its eigenvalues in nonincreasing order, padded with
  zeros) is the published `KWSpectrum.Estimator.IsSpectrumOf ρ r`.
* `ρ_A = Tr_B ρ_AB` is the published `QAlgorithms.traceRight`, `ρ_B = Tr_A ρ_AB` is
  `QAlgorithms.traceLeft`.
* The Specht module `V_λ` of `S_k` is the published `QAlgorithms.Schur.spechtSpace λ` with the
  action `QAlgorithms.Schur.spechtRepresentation λ`.
* A spectral triple `(r^A, r^B, r^AB)` is a point of `ℝ^m × ℝ^n × ℝ^{mn}` (the thesis's
  `ℝ^{m+n+mn}`), with the product topology.
-/

namespace BipartiteQS.KronSpectra

open scoped TensorProduct
open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

noncomputable section

/-- A **spectral triple** `(r^A, r^B, r^AB) ∈ ℝ^m × ℝ^n × ℝ^{mn}` (the thesis's `ℝ^{m+n+mn}`). -/
abbrev SpecTriple (m n : ℕ) : Type := (Fin m → ℝ) × (Fin n → ℝ) × (Fin (m * n) → ℝ)

/-- **Admissible spectral triple** (Problem 1, p. 30): there is a quantum state `ρ_AB` on
`ℂ^m ⊗ ℂ^n` with `Spec ρ_A = r^A`, `Spec ρ_B = r^B`, `Spec ρ_AB = r^AB`. -/
def IsAdmissible {m n : ℕ} (t : SpecTriple m n) : Prop :=
  ∃ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
    IsSpectrumOf (traceRight ρ) t.1 ∧ IsSpectrumOf (traceLeft ρ) t.2.1 ∧
      IsSpectrumOf (ρ.reindex finProdFinEquiv finProdFinEquiv) t.2.2

/-- `CLS` (p. 50, p. 71): the set of all admissible spectral triples `(r^A, r^B, r^AB)` for
`ℂ^m ⊗ ℂ^n`. -/
def CLS (m n : ℕ) : Set (SpecTriple m n) :=
  {t | IsAdmissible t}

/-- `Kron` (p. 50, p. 71): the set of normalised triples `(µ̄, ν̄, λ̄) = (µ/k, ν/k, λ/k)` with
`µ ⊢ (k, m)`, `ν ⊢ (k, n)`, `λ ⊢ (k, mn)`, `k ≥ 1`, for which `g_{µνλ} ≠ 0`. (The normalisation
`λ/k` needs `k ≥ 1`.) -/
def Kron (m n : ℕ) : Set (SpecTriple m n) :=
  {t | ∃ (k : ℕ) (mu : Partition m k) (nu : Partition n k) (la : Partition (m * n) k),
    0 < k ∧ BipartiteQS.SpectraKron.kron mu nu la ≠ 0 ∧ t = (youngFrac mu, youngFrac nu, youngFrac la)}

end

end BipartiteQS.KronSpectra


