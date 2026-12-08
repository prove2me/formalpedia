-- Prove2me | Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI
-- name    : PlanckThermal_QFI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:46.73797+00:00
-- url     : https://prove2.me/theorems/bc19b949-49a8-5f1d-bc2f-65b45fa45f57
-- title:
--   SLD metric $\langle\langle A|A\rangle\rangle_\rho$ and quantum Fisher information $F(\rho_\theta)$
-- statement:
--   For a state $\rho=\sum_ip_i|i\rangle\langle i|$ let $J_\rho[A]=(\rho A+A\rho)/2$, so $J_\rho[|i\rangle\langle j|]=\tfrac{p_i+p_j}2|i\rangle\langle j|$ (A.9)–(A.12). The Bures (SLD) metric is
--
--   $$
--   \langle\langle A|A\rangle\rangle_\rho=\mathrm{Tr}\big[A^\dagger J_\rho^{-1}[A]\big]=\sum_{i,j}\frac{2\,|\langle i|A|j\rangle|^2}{p_i+p_j},
--   $$
--
--   with the terms $p_i+p_j=0$ omitted ($J_\rho^{-1}$ acts on the support of $\rho$). The **quantum Fisher information** of a family $\theta\mapsto\rho_\theta$ is
--
--   $$
--   F(\rho_\theta)=\langle\langle\partial_\theta\rho_\theta|\partial_\theta\rho_\theta\rangle\rangle_{\rho_\theta}\qquad\text{(A.13)}.
--   $$
--
--   For Hermitian $A$ the metric is $\mathrm{Tr}[AJ_\rho^{-1}[A]]$; for the commutator $C=[\dot H,\rho]$ it is the rotation QFI $\mathrm{Tr}\big[[\dot H,\rho]J_\rho^{-1}[\rho,\dot H]\big]$ of (B.15)–(B.16).
--
--   **Formalization Note** The eigenbasis is Mathlib's `eigenvectorUnitary` of the Hermitian matrix $\rho$ (the value does not depend on the choice); a non-Hermitian first argument is given the value $0$. The derivative $\partial_\theta\rho_\theta$ is taken entrywise.
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Supplemental Material A, Eqs. (A.9)–(A.13), p. SM 2 (PDF p. 9)

import Mathlib

open Matrix

namespace PlanckThermal

/-!
# The SLD quantum Fisher information

arXiv:2506.19188v1, Supplemental Material A, Eqs. (A.9)–(A.13), p. SM 2.

For a state `ρ = Σᵢ pᵢ |i⟩⟨i|` and an operator `A`, the Bures (SLD) metric is
`⟨⟨A|A⟩⟩_ρ = Tr[A† J_ρ⁻¹[A]]` with `J_ρ[|i⟩⟨j|] = ((pᵢ + pⱼ)/2) |i⟩⟨j|` (A.9)–(A.12), i.e.

  `⟨⟨A|A⟩⟩_ρ = Σ_{i,j} 2 |⟨i|A|j⟩|² / (pᵢ + pⱼ)`,

where the terms with `pᵢ + pⱼ = 0` (both indices in the kernel of `ρ`) are omitted: `J_ρ⁻¹` acts on
the support of `ρ`. For a Hermitian `A` this is `Tr[A J_ρ⁻¹[A]]`. The quantum Fisher information of a
family `θ ↦ ρ_θ` is `F(ρ_θ) = ⟨⟨∂_θρ_θ|∂_θρ_θ⟩⟩_{ρ_θ}` (A.13).

**Formalization Note.** The eigenbasis is Mathlib's `eigenvectorUnitary` of the Hermitian matrix
`ρ` (the value does not depend on the choice of eigenbasis); a non-Hermitian first argument gets the
value `0` (never used: every statement takes density matrices). The derivative `∂_θρ_θ` is taken
entrywise; statements that use it assume entrywise differentiability where the source does.
-/

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The SLD (Bures) metric `⟨⟨A|A⟩⟩_ρ = Tr[A† J_ρ⁻¹[A]] = Σ_{i,j} 2|A_{ij}|²/(pᵢ + pⱼ)` in an
eigenbasis of `ρ`, terms with `pᵢ + pⱼ = 0` omitted (Eqs. (A.9)–(A.12)). -/
noncomputable def sldMetric (ρ A : Matrix d d ℂ) : ℝ :=
  if hρ : ρ.IsHermitian then
    ∑ i, ∑ j,
      (if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
       else 2 * ‖((hρ.eigenvectorUnitary : Matrix d d ℂ)ᴴ * A *
            (hρ.eigenvectorUnitary : Matrix d d ℂ)) i j‖ ^ 2 /
            (hρ.eigenvalues i + hρ.eigenvalues j))
  else 0

/-- Entrywise derivative `∂_θ ρ_θ` of a matrix-valued function at `θ`. -/
noncomputable def matDeriv {ι : Type} (ρ : ℝ → Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => deriv (fun x => ρ x i j) θ

/-- The quantum Fisher information `F(ρ_θ) = ⟨⟨∂_θρ_θ|∂_θρ_θ⟩⟩_{ρ_θ}` of the family `ρ` at `θ`
(Eq. (A.13)). -/
noncomputable def qfi (ρ : ℝ → Matrix d d ℂ) (θ : ℝ) : ℝ :=
  sldMetric (ρ θ) (matDeriv ρ θ)

end PlanckThermal


