-- Prove2me | Definitions.hex_4d.hex_89.Def_PriorAgnosticIC_etaVal
-- name    : PriorAgnosticIC_etaVal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:02.722092+00:00
-- url     : https://prove2.me/theorems/4d896453-517f-5313-86de-d24c468a6985
-- title:
--   Error terms $\eta_\Psi$, $\eta_\Phi$ and $\epsilon_i=\min\{\eta_\Psi,\eta_\Phi,1\}$ of Theorems 4.1 and 4.2 (corrected $+\infty$ convention)
-- statement:
--   Each error term $\eta=\text{num}/\text{den}$ is read as $+\infty$ unless its denominator is positive, and $\epsilon=\min\{\eta_\Psi,\eta_\Phi,1\}$. With $c=2\sqrt{2W_2(\mathcal D)\ln(2K)}$ and $\tilde\Delta=\Delta-2\rho\Psi_{\max}(\mathcal D)$: Theorem 4.1 uses $\eta_\Psi=R\tilde\Delta/(\alpha(\tilde\Delta-R-c))$, $\eta_\Phi=R\Delta/(\alpha(\Delta-(R+c+2\rho\Phi(\mathcal D))))$; Theorem 4.2 uses $N=R+2\rho\Phi(\mathcal D)+c$, $\eta_\Psi=N\tilde\Delta/(\alpha(\tilde\Delta-R-c))$, $\eta_\Phi=N\Delta/(\alpha(\Delta-2\rho\Phi(\mathcal D)-R-c))$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Theorems 4.1-4.2, pp. 16-17 (PDF 16-17)

import Mathlib
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax

set_option autoImplicit false

namespace PriorAgnosticIC

/-- An error term `η = num / den`, read as `+∞` unless its denominator `den` is positive (the
declared correction of the paper's "well-defined only if positive, otherwise `+∞`").

arXiv:2602.20465v1, Theorems 4.1-4.2, pp. 16-17 (PDF 16-17). -/
noncomputable def etaVal (num den : ℝ) : WithTop ℝ :=
  if 0 < den then ((num / den : ℝ) : WithTop ℝ) else ⊤

/-- `ε = min{η_Ψ, η_Φ, 1}` as a real number (the minimum is at most `1`, never `+∞`). -/
noncomputable def epsMin (ηΨ ηΦ : WithTop ℝ) : ℝ :=
  WithTop.untopD 1 (min (min ηΨ ηΦ) (1 : WithTop ℝ))

/-- The concentration term `2 √(2 W_2(D) ln(2K))`, `K = |A|` = `card`. -/
noncomputable def concTerm {T : ℕ} (card : ℕ) (D : Fin T → ℝ) : ℝ :=
  2 * Real.sqrt (2 * W2 D * Real.log (2 * (card : ℝ)))

/-- **Theorem 4.1's error term** for an agent with temporal belief `D` and expected `D`-weighted
swap-regret guarantee `R`, with `Δ̃ = Δ − 2ρ Ψ_max(D)` and `c = 2√(2 W_2(D) ln(2K))`:
`η_Ψ = R Δ̃ / (α(Δ̃ − R − c))`, `η_Φ = R Δ / (α(Δ − (R + c + 2ρΦ(D))))`, `ε = min{η_Ψ, η_Φ, 1}`.

arXiv:2602.20465v1, Theorem 4.1, p. 16 (PDF 16). -/
noncomputable def epsSwap {T : ℕ} (card : ℕ) (α Δ ρ : ℝ) (D : Fin T → ℝ) (R : ℝ) : ℝ :=
  let Δt := Δ - 2 * ρ * psiMax D
  let c := concTerm card D
  epsMin (etaVal (R * Δt) (α * (Δt - R - c)))
    (etaVal (R * Δ) (α * (Δ - (R + c + 2 * ρ * phiD D))))

/-- **Theorem 4.2's error term** for an agent with temporal belief `D` and expected `D`-weighted
external-regret guarantee `R`, with `N = R + 2ρΦ(D) + c`:
`η_Ψ = N Δ̃ / (α(Δ̃ − R − c))`, `η_Φ = N Δ / (α(Δ − 2ρΦ(D) − R − c))`, `ε = min{η_Ψ, η_Φ, 1}`.

arXiv:2602.20465v1, Theorem 4.2, p. 17 (PDF 17). -/
noncomputable def epsExt {T : ℕ} (card : ℕ) (α Δ ρ : ℝ) (D : Fin T → ℝ) (R : ℝ) : ℝ :=
  let Δt := Δ - 2 * ρ * psiMax D
  let c := concTerm card D
  let N := R + 2 * ρ * phiD D + c
  epsMin (etaVal (N * Δt) (α * (Δt - R - c)))
    (etaVal (N * Δ) (α * (Δ - 2 * ρ * phiD D - R - c)))

end PriorAgnosticIC


