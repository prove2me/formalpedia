-- Prove2me | Definitions.hex_71.hex_f0.Def_SpectralAmpFQ_Hamiltonian
-- name    : SpectralAmpFQ_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.278613+00:00
-- url     : https://prove2.me/theorems/71f09cbd-bcf5-5c58-a1a1-490ab7ba9576
-- title:
--   First-quantized plane-wave Hamiltonian $H=T+V+U$ and $H_{\mathrm{UEG}}=T+V$
-- statement:
--   On the $\eta$-electron register space, with $L$ nuclei of charges $\zeta_\ell$ at positions $R_\ell\in\mathbb R^3$ (Born–Oppenheimer):
--   $$T=\sum_{j=1}^\eta\sum_{p\in G}\frac{\|k_p\|^2}{2}|p\rangle\langle p|_j,\qquad V=\frac{2\pi}{\Omega}\sum_{i\ne j}\sum_{p,q\in G}\sum_{\substack{\nu\in G_0\\ q-\nu\in G,\ p+\nu\in G}}\frac{1}{\|k_\nu\|^2}|p+\nu\rangle\langle p|_i\,|q-\nu\rangle\langle q|_j,$$
--   $$U=-\frac{4\pi}{\Omega}\sum_{\ell=1}^L\sum_{j=1}^\eta\sum_{p\in G}\sum_{\substack{\nu\in G_0\\ p-\nu\in G}}\zeta_\ell\frac{e^{ik_\nu\cdot R_\ell}}{\|k_\nu\|^2}|p-\nu\rangle\langle p|_j,$$
--   $H=T+V+U$ (Eq. (4)) and $H_{\mathrm{UEG}}=T+V$ (Eq. (8)). $V$ sums over ordered pairs $i\neq j$.
--
--   `AboveGround H E₀` says that some normalized vector $\psi$ has $\mathrm{Re}\langle\psi|H|\psi\rangle\le E_0$. For Hermitian $H$ this is exactly $E_0\ge\lambda_{\min}(H)$. It holds for the ground-state energy of any invariant sector, in particular the fermionic one.
--
--   **Formalization Note** The nuclei are indexed by any finite type, and positions are `Fin 3 → ℝ`. The theorems use `Fin L`, and the supercell theorems use `Fin L × (Fin 3 → Fin m)`.
-- source:
--   arXiv:2607.15358v1, Eqs. (4)-(8), pp. 3-4

import Mathlib
import Definitions.hex_a8.hex_cd.Def_SpectralAmpFQ_Registers

set_option autoImplicit false

noncomputable section

/-!
# The first-quantized plane-wave Hamiltonian

arXiv:2607.15358v1, Eqs. (4)-(8), p. 3-4 (Born–Oppenheimer; η electrons, nuclei `ℓ ∈ ι` with
charges `ζ ℓ` at positions `R ℓ ∈ ℝ³`):

* `kinT = T = Σ_j Σ_{p ∈ G} (‖k_p‖²/2) |p⟩⟨p|_j` (5)
* `interV = V = (2π/Ω) Σ_{i ≠ j} Σ_{p,q ∈ G} Σ_{ν ∈ G₀, q-ν ∈ G, p+ν ∈ G} ‖k_ν‖⁻² |p+ν⟩⟨p|_i |q-ν⟩⟨q|_j`
  (6), ordered pairs `i ≠ j`
* `nucU = U = -(4π/Ω) Σ_ℓ Σ_j Σ_{p ∈ G} Σ_{ν ∈ G₀, p-ν ∈ G} ζ_ℓ e^{i k_ν·R_ℓ} ‖k_ν‖⁻² |p-ν⟩⟨p|_j` (7)
* `Ham = H = T + V + U` (4), `HamUEG = H_UEG = T + V` (8).

`AboveGround H E₀` says that `E₀` is at least the least eigenvalue of `H`, in the variational
form: some normalized vector `ψ` has energy `⟨ψ|H|ψ⟩ ≤ E₀`. For Hermitian `H` this is exactly
`λ_min(H) ≤ E₀`; it holds for the ground-state energy of any sector (e.g. the fermionic one).
-/

namespace SpectralAmpFQ

open Classical

/-- Kinetic energy `T` (Eq. (5)). -/
def kinT (η n : ℕ) (Ω : ℝ) : Matrix (Reg η n) (Reg η n) ℂ :=
  ∑ j : Fin η, liftAt j (Matrix.diagonal fun p : ↥(gridG n) => ((kSq Ω p / 2 : ℝ) : ℂ))

/-- Electron-electron interaction `V` (Eq. (6)), sum over ordered pairs `i ≠ j`. -/
def interV (η n : ℕ) (Ω : ℝ) : Matrix (Reg η n) (Reg η n) ℂ :=
  ((2 * Real.pi / Ω : ℝ) : ℂ) •
    ∑ i : Fin η, ∑ j ∈ (Finset.univ.filter fun j : Fin η => j ≠ i), ∑ ν ∈ gridG0 n,
      ((1 / kSq Ω ν : ℝ) : ℂ) •
        (liftAt i (shiftOp (S := gridG n) (T := gridG n) (-ν)) *
          liftAt j (shiftOp (S := gridG n) (T := gridG n) ν))

/-- Electron-nuclear interaction `U` (Eq. (7)), phase `e^{+i k_ν·R_ℓ}`. -/
def nucU {ι : Type*} [Fintype ι] (η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) :
    Matrix (Reg η n) (Reg η n) ℂ :=
  -(((4 * Real.pi / Ω : ℝ) : ℂ) •
    ∑ ℓ, ∑ j : Fin η, ∑ ν ∈ gridG0 n,
      ((ζ ℓ : ℂ) * Complex.exp (Complex.I * (kdot Ω ν (R ℓ) : ℂ)) / (kSq Ω ν : ℂ)) •
        liftAt j (shiftOp (S := gridG n) (T := gridG n) ν))

/-- `H = T + V + U` (Eq. (4)). -/
def Ham {ι : Type*} [Fintype ι] (η n : ℕ) (Ω : ℝ) (ζ : ι → ℝ) (R : ι → Fin 3 → ℝ) :
    Matrix (Reg η n) (Reg η n) ℂ :=
  kinT η n Ω + interV η n Ω + nucU η n Ω ζ R

/-- `H_UEG = T + V` (Eq. (8)). -/
def HamUEG (η n : ℕ) (Ω : ℝ) : Matrix (Reg η n) (Reg η n) ℂ :=
  kinT η n Ω + interV η n Ω

/-- `E₀ ≥ λ_min(H)`, variationally: some normalized `ψ` has `Re ⟨ψ|H|ψ⟩ ≤ E₀`. -/
def AboveGround {κ : Type*} [Fintype κ] (H : Matrix κ κ ℂ) (E₀ : ℝ) : Prop :=
  ∃ ψ : κ → ℂ, dotProduct (star ψ) ψ = 1 ∧ (dotProduct (star ψ) (H.mulVec ψ)).re ≤ E₀

end SpectralAmpFQ


