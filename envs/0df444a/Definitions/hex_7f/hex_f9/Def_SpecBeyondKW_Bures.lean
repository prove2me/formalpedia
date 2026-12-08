-- Prove2me | Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures
-- name    : SpecBeyondKW_Bures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:52.434654+00:00
-- url     : https://prove2.me/theorems/7ff930df-5b6e-5f42-a93f-48a898ca41e5
-- title:
--   Bures distance, Bures χ²-divergence and the estimators ρ̃, ρ̃_χ² (Definitions 6.3, 6.7, Eqs. (47), (54))
-- statement:
--   $D_B(\rho,\sigma)^2=\mathrm{tr}\rho+\mathrm{tr}\sigma-2F(\rho,\sigma)$, $F=\|\sqrt\rho\sqrt\sigma\|_1$; $D_{\chi^2}(\rho\|\sigma)=\sum_{i,j}\frac{2}{\sigma_i+\sigma_j}|\langle e_i|(\rho-\sigma)|e_j\rangle|^2$ in an eigenbasis of $\sigma$ when $\mathrm{supp}\rho\subseteq\mathrm{supp}\sigma$, else $\infty$; $\tilde\rho=\hat\rho+\frac{2d}{n}I$; $\tilde\rho_{\chi^2}=\Pi\hat\rho\Pi+\eta_1\Pi+\eta_2\bar\Pi$ with $\Pi$ the projector onto the top $r$ eigenvectors of $\hat\rho$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Definitions 6.3, 6.7, 6.10, Eqs. (47), (54), p. 48 (PDF 48)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Bures distance for (unnormalized) PSD matrices** (Definition 6.3, p. 48):
`D_B(ρ, σ)² = tr ρ + tr σ − 2 F(ρ, σ)` with the fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ = tr √(√ρ σ √ρ)`
(the published `QAlgorithms.rootFidelity`, p. 48). -/
def buresDist {a : Type} [Fintype a] [DecidableEq a] (ρ σ : Matrix a a ℂ) : ℝ :=
  Real.sqrt (rtr ρ + rtr σ - 2 * QAlgorithms.rootFidelity ρ σ)

open Classical in
/-- **Bures χ²-divergence** (Definitions 6.7 and 6.10, pp. 50, 54): for PSD `ρ`, `σ` with
`supp ρ ⊆ supp σ` (equivalently `ker σ ⊆ ker ρ`),
`D_χ²(ρ‖σ) = Σ_{i,j} 2/(σᵢ + σⱼ) · |⟨eᵢ|(ρ − σ)|eⱼ⟩|²` in an orthonormal eigenbasis `{eᵢ}` of `σ`
with eigenvalues `σᵢ` ("extended via unitary invariance"; the value does not depend on the
eigenbasis), and `D_χ²(ρ‖σ) = ∞` otherwise. Terms with `σᵢ + σⱼ = 0` vanish under the support
condition (`2/0 = 0` in Lean). Values in `ℝ≥0∞`. -/
def chiSq {a : Type} [Fintype a] [DecidableEq a] (ρ σ : Matrix a a ℂ) : ENNReal :=
  if hσ : σ.IsHermitian then
    if ∀ x : a → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0 then
      ENNReal.ofReal (∑ i, ∑ j, 2 / (hσ.eigenvalues i + hσ.eigenvalues j) *
        ‖braket (fun y => (hσ.eigenvectorUnitary : Matrix a a ℂ) y i) (ρ - σ)
          (fun y => (hσ.eigenvectorUnitary : Matrix a a ℂ) y j)‖ ^ 2)
    else ⊤
  else ⊤

/-- **The PSD estimator `ρ̃ = ρ̂ + (2d/n) · I_d`** (Eq. (47), p. 49). -/
def rhoTilde {d : ℕ} (n : ℕ) (ρhat : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ρhat + ((2 * d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- **The full-rank estimator `ρ̃_χ² = Π ρ̂ Π + η₁ Π + η₂ Π̄`** (Eq. (54), p. 54), where
`Π = Σ_{i ≤ r} |vᵢ⟩⟨vᵢ|` is the projector onto the top `r` eigenvectors of `ρ̂` in the ordered
eigenbasis `v` and `Π̄ = I − Π`. -/
def rhoTildeChi2 {d : ℕ} (ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (r : ℕ)
    (η₁ η₂ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  topProj v r * ρhat * topProj v r + (η₁ : ℂ) • topProj v r + (η₂ : ℂ) • (1 - topProj v r)

end SpecBeyondKW


