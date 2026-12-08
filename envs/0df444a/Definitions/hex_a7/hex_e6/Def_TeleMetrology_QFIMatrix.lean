-- Prove2me | Definitions.hex_a7.hex_e6.Def_TeleMetrology_QFIMatrix
-- name    : TeleMetrology_QFIMatrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:10.151253+00:00
-- url     : https://prove2.me/theorems/a7e6652f-22f6-5f79-817b-1edf31a7ef0f
-- title:
--   The SLD quantum Fisher information matrix $I_\Theta$ (Eq. (54))
-- statement:
--   For a family $\Theta\mapsto\rho(\Theta)$ of $\kappa\times\kappa$ density matrices, $\Theta\in\mathbb R^m$, with eigen-decomposition $\rho(\Theta)=\sum_kD_k|e_k\rangle\langle e_k|$ and entrywise partial derivatives $\partial_\mu\rho$,
--   $$I^{\mu\nu}_\Theta=\operatorname{Tr}\Big[\rho\frac{L_\mu L_\nu+L_\nu L_\mu}2\Big],\qquad L_\mu=\sum_{j,k:\,D_j+D_k>0}\frac{2}{D_j+D_k}\langle e_j|\partial_\mu\rho|e_k\rangle|e_j\rangle\langle e_k|,$$
--   which in the eigenbasis is $\sum_{j,k:\,D_j+D_k>0}2\operatorname{Re}(A^\mu_{jk}A^\nu_{kj})/(D_j+D_k)$, $A^\mu=U^\dagger(\partial_\mu\rho)U$.
--
--   **Formalization Note** The eigen-decomposition is Mathlib's spectral theorem for Hermitian matrices; the value is $0$ when $\rho(\Theta)$ is not Hermitian (never for states).
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (54), p. 11

import Mathlib

open scoped ComplexOrder

/-!
# The SLD quantum Fisher information matrix

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3,
Sec. III, Eq. (54), p. 11 (PDF 11).

For a family `Θ ↦ ρ(Θ)` of finite-dimensional states, `Θ ∈ ℝ^m` (`EuclideanSpace ℝ (Fin m)`),
with spectral decomposition `ρ(Θ) = ∑_k D_k |e_k⟩⟨e_k|`:
`I^{μν}_Θ = Tr[ρ (L_μ L_ν + L_ν L_μ)/2]`,
`L_μ = ∑_{j,k : D_j + D_k > 0} 2/(D_j + D_k) ⟨e_j| ∂ρ/∂θ_μ |e_k⟩ |e_j⟩⟨e_k|` (Eq. (54)).
Expanding the trace in the eigenbasis gives
`I^{μν}_Θ = ∑_{j,k : D_j + D_k > 0} 2 Re(A^μ_{jk} A^ν_{kj}) / (D_j + D_k)`,
`A^μ = U† (∂ρ/∂θ_μ) U`, `U` the unitary of eigenvectors; this is what `qfiMatrix` computes
(eigen-decomposition from Mathlib's spectral theorem `Matrix.IsHermitian.eigenvectorUnitary`).
The partial derivatives are taken entrywise (`fderiv` of each entry in the direction `e_μ`).
-/

noncomputable section

namespace TeleMetrology

open Matrix

/-- Entrywise partial derivative `∂ρ/∂θ_μ` at `Θ`. -/
def partialDeriv {m : ℕ} {κ : Type} (ρ : EuclideanSpace ℝ (Fin m) → Matrix κ κ ℂ)
    (Θ : EuclideanSpace ℝ (Fin m)) (μ : Fin m) : Matrix κ κ ℂ :=
  fun i j => fderiv ℝ (fun t => ρ t i j) Θ (EuclideanSpace.single μ 1)

/-- **QFI matrix** `I_Θ(ρ)` (Eq. (54)) of the family `ρ` at `Θ`: a real symmetric `m × m`
matrix (`0` if `ρ(Θ)` is not Hermitian). -/
def qfiMatrix {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix κ κ ℂ) (Θ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : (ρ Θ).IsHermitian then
    fun μ ν => ∑ j, ∑ k,
      if 0 < h.eigenvalues j + h.eigenvalues k then
        2 * (((h.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * partialDeriv ρ Θ μ *
                (h.eigenvectorUnitary : Matrix κ κ ℂ)) j k *
              ((h.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * partialDeriv ρ Θ ν *
                (h.eigenvectorUnitary : Matrix κ κ ℂ)) k j).re /
          (h.eigenvalues j + h.eigenvalues k)
      else 0
  else 0

end TeleMetrology


