-- Prove2me | Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
-- name    : FullyConnectedAreaLaw_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:14.851635+00:00
-- url     : https://prove2.me/theorems/e6a0a8f3-11db-5edf-9437-31d0faf7ed05
-- title:
--   k-local Hamiltonians with Kac-scaled couplings (S.5), gapped ground states, and the constants γ, n₀, η, z̃, C₁, C₂, 𝔆_α
-- statement:
--   1. A $k$-local family $(h_Z)_{Z\subseteq\Lambda}$: each $h_Z$ Hermitian, supported on $Z$, $h_Z=0$ for $|Z|>k$; $H=\sum_Z h_Z$ (Eqs. (1), (S.4)).
--   2. Condition (S.5): $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$; $\bar g=g_0+g_1$ (S.6).
--   3. $\Omega$ is a nondegenerate ground state with energy $E_0$ and gap at least $\Delta$: $\|\Omega\|=1$, $H\Omega=E_0\Omega$, $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$.
--   4. Constants: $\gamma=6k^2$; $n_0=(12\gamma g_1d^2/\Delta)^2\,8\bar g/\Delta$ (S.37); $\eta=2^{2k+4}\bar g$, $\tilde z=2^{12}\gamma^2d^4(\bar g/\Delta)^3$ (S.85); $C_1=2+16e^{\tilde z/k}$, $C_2=[4\Delta/((\tilde z+2k)(16e\eta k+\Delta))]^{1/2}$ (S.87); $\mathfrak C_\alpha=(\tilde z+1)^{d-1}+4^{d-1}C_1^{2\alpha}[2+(2d)!/(2\alpha C_2)^{2d}]$ (S.185).
--
--   **Formalization Note** The decomposition $(h_Z)$ is data (the RE decomposition depends on it). The pair condition is read for $i\ne i'$ (at $i=i'$ it would contradict (S.6)).
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Eqs. (1)-(4), pp. 2-3; Eqs. (S.4)-(S.7), SI p. 2 (PDF 13); Eqs. (S.37), (S.85), (S.87), (S.185), SI pp. 5, 9, 20 (PDF 16, 20, 31)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# k-local Hamiltonians with Kac-scaled couplings, gapped ground states, and the paper's constants

D. Kim and T. Kuwahara, arXiv:2411.02140v3: Eqs. (1)-(4), p. 2-3; Supplementary Note 1,
Eqs. (S.4)-(S.7), SI p. 2 (PDF 13); Theorem 1 (γ = 6k²), SI p. 4 (PDF 15); Corollary 1, Eq. (S.37),
SI p. 5 (PDF 16); Theorem 2, Eqs. (S.85), (S.87), SI p. 9 (PDF 20); Theorem 3, Eq. (S.185),
SI p. 20 (PDF 31).

**Formalization Note.** The Hamiltonian is given with its decomposition `(h_Z)_{Z ⊆ Λ}` (the RE
decomposition of Supplementary Note 4 D depends on it). `h_Z` is Hermitian, supported on `Z`, and
zero for `|Z| > k`; `H = Σ_Z h_Z`. Condition (S.5) is `‖h_{{i}}‖ ≤ g₀` for every site and
`Σ_{Z ∋ i, i'} ‖h_Z‖ ≤ g₁/n` for every pair of distinct sites `i ≠ i'`. A gapped ground state with
ground energy `E₀` and gap at least `Δ` is a unit vector `Ω` with `HΩ = E₀Ω` and
`⟨ψ, (H − E₀)ψ⟩ ≥ Δ‖ψ‖²` for every `ψ ⊥ Ω` (with `Δ > 0` this is nondegeneracy plus gap `≥ Δ`).
-/

open Classical

/-- `(h_Z)_{Z ⊆ Λ}` is a `k`-local family of Hermitian interaction terms (Eqs. (S.2), (S.4)):
each `h_Z` is Hermitian, supported on `Z`, and `h_Z = 0` whenever `|Z| > k`. -/
def IsKLocalFamily {n d : ℕ} (k : ℕ) (h : Finset (Fin n) → Op n d) : Prop :=
  ∀ Z : Finset (Fin n), (h Z).IsHermitian ∧ IsSupportedOn (h Z) Z ∧ (k < Z.card → h Z = 0)

/-- The Kac-scaled coupling condition (S.5): `‖h_{{i}}‖ ≤ g₀` for all `i ∈ Λ` and
`Σ_{Z : Z ∋ i, i'} ‖h_Z‖ ≤ g₁/n` for all `i ≠ i'`. -/
def KacBound {n d : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d) : Prop :=
  (∀ i : Fin n, opNorm (h {i}) ≤ g0) ∧
  ∀ i i' : Fin n, i ≠ i' →
    ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z), opNorm (h Z) ≤ g1 / n

/-- The Hamiltonian `H = Σ_{Z : |Z| ≤ k} h_Z` (Eq. (S.4)). -/
def ham {n d : ℕ} (h : Finset (Fin n) → Op n d) : Op n d := ∑ Z : Finset (Fin n), h Z

/-- `ḡ := g₀ + g₁` (Eq. (S.6)). -/
def gbar (g0 g1 : ℝ) : ℝ := g0 + g1

/-- `Ω` is a nondegenerate ground state of `H` with ground energy `E₀` and spectral gap at least
`Δ`: `‖Ω‖ = 1`, `HΩ = E₀Ω`, and `⟨ψ, (H − E₀)ψ⟩ ≥ Δ‖ψ‖²` for all `ψ ⊥ Ω`. -/
def IsGappedGroundState {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (Ω : ι → ℂ)
    (E0 Δ : ℝ) : Prop :=
  vnorm Ω = 1 ∧ H *ᵥ Ω = (E0 : ℂ) • Ω ∧
  ∀ ψ : ι → ℂ, inner Ω ψ = 0 → Δ * vnorm ψ ^ 2 ≤ (expect (H - (E0 : ℂ) • (1 : Matrix ι ι ℂ)) ψ).re

/-- `γ = 6k²` (Theorem 1, Lemma 2). -/
def gammaK (k : ℕ) : ℝ := 6 * (k : ℝ) ^ 2

/-- `n₀ := (12γg₁d²/Δ)² · 8ḡ/Δ` (Eqs. (S.37), (S.84)). -/
def nZero (k d : ℕ) (g0 g1 Δ : ℝ) : ℝ :=
  (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (8 * gbar g0 g1 / Δ)

/-- `η = 2^{2k+4} ḡ` (Eq. (S.85)). -/
def etaConst (k : ℕ) (g0 g1 : ℝ) : ℝ := 2 ^ (2 * k + 4) * gbar g0 g1

/-- `z̃ := 2^{12} γ² d⁴ (ḡ/Δ)³` (Eq. (S.85)). -/
def zTilde (k d : ℕ) (g0 g1 Δ : ℝ) : ℝ :=
  2 ^ 12 * gammaK k ^ 2 * (d : ℝ) ^ 4 * (gbar g0 g1 / Δ) ^ 3

/-- `C₁ := 2 + 16 e^{z̃/k}` (Eq. (S.87)). -/
def C1 (k d : ℕ) (g0 g1 Δ : ℝ) : ℝ := 2 + 16 * Real.exp (zTilde k d g0 g1 Δ / k)

/-- `C₂ := [4Δ / ((z̃ + 2k)(16eηk + Δ))]^{1/2}` (Eq. (S.87)), `e = exp 1`. -/
def C2 (k d : ℕ) (g0 g1 Δ : ℝ) : ℝ :=
  Real.sqrt (4 * Δ / ((zTilde k d g0 g1 Δ + 2 * k) *
    (16 * Real.exp 1 * etaConst k g0 g1 * k + Δ)))

/-- `𝔆_α := (z̃ + 1)^{d−1} + 4^{d−1} C₁^{2α} [2 + (2d)!/(2αC₂)^{2d}]` (Eq. (S.185)). -/
def frakC (k d : ℕ) (g0 g1 Δ α : ℝ) : ℝ :=
  (zTilde k d g0 g1 Δ + 1) ^ (d - 1) + 4 ^ (d - 1) * C1 k d g0 g1 Δ ^ (2 * α) *
    (2 + ((2 * d).factorial : ℝ) / (2 * α * C2 k d g0 g1 Δ) ^ (2 * d))

end FullyConnectedAreaLaw


