-- Prove2me | Definitions.hex_72.hex_5f.Def_UnivCorrDetect_PetzRenyi
-- name    : UnivCorrDetect_PetzRenyi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:18.233393+00:00
-- url     : https://prove2.me/theorems/725fe91f-3d2a-5431-984f-ec92912777ec
-- title:
--   Petz Rényi relative entropy $\overline D_\alpha$ (3) and Petz Rényi mutual informations $\overline I^{\downarrow}_\alpha(A:B)$ (7), $\overline I^{\downarrow}_\alpha(B:A)$ (52)
-- statement:
--   Logarithms are base 2.
--
--   * (Eq. (3)) For $\alpha\in(0,1)\cup(1,\infty)$, $\overline D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\operatorname{Tr}[\rho^\alpha\sigma^{1-\alpha}]$ if $\operatorname{supp}\rho\subset\operatorname{supp}\sigma$, or if $\operatorname{supp}\rho\not\perp\operatorname{supp}\sigma$ and $0<\alpha<1$; otherwise $+\infty$. The value lies in $\overline{\mathbb R}$ (`EReal`). Powers act on the support ($0^\beta=0$ for $\beta\ne0$). For positive semidefinite matrices $\operatorname{supp}\rho\perp\operatorname{supp}\sigma$ means $\rho\sigma=0$, and $\operatorname{supp}\rho\subset\operatorname{supp}\sigma$ means $\ker\sigma\subset\ker\rho$. At orders the paper leaves undefined ($\alpha\le0$, $\alpha=1$) the value is $+\infty$. These orders are never used.
--   * (Eq. (7)) $\overline I^{\downarrow}_\alpha(A:B)_\rho=\inf_{\sigma_B\in\mathcal D(\mathcal H_B)}\overline D_\alpha(\rho_{AB}\|\rho_A\otimes\sigma_B)$.
--   * (Eq. (52)) $\overline I^{\downarrow}_\alpha(B:A)_\rho=\inf_{\sigma_A\in\mathcal D(\mathcal H_A)}\overline D_\alpha(\rho_{AB}\|\sigma_A\otimes\rho_B)$ (optimization on the first system; used in Proposition 8).
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Section II.A, Eqs. (3), (7), p. 3; Eq. (52), p. 9

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Petz Rényi relative entropy and Petz Rényi mutual information

arXiv:2609.29954v1, Section II.A, Eqs. (3), (7) and (52) (pp. 3, 9). Logarithms are base 2.

* Eq. (3): for `α ∈ (0,1) ∪ (1,∞)`,
  `D̄_α(ρ‖σ) = (1/(α−1)) log Tr[ρ^α σ^{1−α}]` when `supp ρ ⊂ supp σ`, or when
  `supp ρ ⊄⊥ supp σ` and `0 < α < 1`; `+∞` otherwise. Values are in `EReal`.
  Matrix powers are taken by the continuous functional calculus with `Real.rpow`, so `0^β = 0` for
  every `β ≠ 0` (powers act on the support, the generalized-inverse convention for `α > 1`).
  For positive semidefinite `ρ, σ`, "`supp ρ ⊥ supp σ`" is `ρ σ = 0`.
* Eq. (7): `Ī↓_α(A:B)_ρ = inf_{σ_B ∈ D(H_B)} D̄_α(ρ_{AB} ‖ ρ_A ⊗ σ_B)` (`petzRenyiMI`).
* Eq. (52): `Ī↓_α(B:A)_ρ = inf_{σ_A ∈ D(H_A)} D̄_α(ρ_{AB} ‖ σ_A ⊗ ρ_B)` (`petzRenyiMIFirst`, the
  optimization on the first system, used in Proposition 8).
-/

namespace UnivCorrDetect

open Matrix
open scoped Kronecker ComplexOrder

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Support inclusion `supp ρ ⊂ supp σ`, i.e. `ker σ ⊂ ker ρ`. -/
def SupportLE (ρ σ : Matrix a a ℂ) : Prop := ∀ v : a → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

open Classical in
/-- The Petz Rényi relative entropy `D̄_α(ρ‖σ)` of Eq. (3), base 2, in `EReal`. At `α = 1` and
`α ≤ 0`, where Eq. (3) does not define it, the value is `⊤` (never used). -/
noncomputable def petzRenyi (α : ℝ) (ρ σ : Matrix a a ℂ) : EReal :=
  if (0 < α ∧ α < 1 ∧ (SupportLE ρ σ ∨ ρ * σ ≠ 0)) ∨ (1 < α ∧ SupportLE ρ σ) then
    (((1 / (α - 1)) * Real.logb 2
      ((cfc (fun x : ℝ => x ^ α) ρ * cfc (fun x : ℝ => x ^ (1 - α)) σ).trace.re) : ℝ) : EReal)
  else ⊤

/-- The Petz Rényi mutual information `Ī↓_α(A:B)_ρ = inf_{σ_B} D̄_α(ρ_{AB} ‖ ρ_A ⊗ σ_B)` (Eq. (7)),
the infimum over all density matrices `σ_B`, in `EReal`. -/
noncomputable def petzRenyiMI (α : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ σ : {σ : Matrix b b ℂ // QAlgorithms.IsDensityMatrix σ},
    petzRenyi α ρ (QAlgorithms.traceRight ρ ⊗ₖ σ.1)

/-- The Petz Rényi mutual information with the optimization on the first system,
`Ī↓_α(B:A)_ρ = inf_{σ_A} D̄_α(ρ_{AB} ‖ σ_A ⊗ ρ_B)` (Eq. (52)), in `EReal`. -/
noncomputable def petzRenyiMIFirst (α : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ σ : {σ : Matrix a a ℂ // QAlgorithms.IsDensityMatrix σ},
    petzRenyi α ρ (σ.1 ⊗ₖ QAlgorithms.traceLeft ρ)

end UnivCorrDetect


