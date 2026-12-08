-- Prove2me | Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde
-- name    : PlanckThermal_ChiTilde
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:28.875613+00:00
-- url     : https://prove2.me/theorems/da095119-872a-5756-8f66-cd29b0e1259b
-- title:
--   Thermal QFI $F^{\rm th}_\kappa(\beta,\bar H)$, $\tilde\chi(\bar H)$, $\tilde\chi(\rho)$ and the coefficients of (D.3), (D.5)
-- statement:
--   The **thermal QFI** $F^{\rm th}_\kappa(\beta,\bar H)$ is the quantum Fisher information of $\delta\mapsto\omega(\beta,\bar H+\delta\kappa)$ at $\delta=0$, and (Eq. (7))
--
--   $$
--   \tilde\chi(\bar H)=\sup_{\kappa=\kappa^\dagger,\ \|\kappa\|\neq0}\frac{\sqrt{F^{\rm th}_\kappa(\beta,\bar H)}}{\beta\|\kappa\|}.
--   $$
--
--   For a full-rank state $\rho=e^{-X}/\mathrm{Tr}\,e^{-X}$ ($X=-\ln\rho$, Eq. (D.1)) and a Hermitian direction $X'$, the exponential family is $\theta\mapsto e^{-(X+\theta X')}/\mathrm{Tr}\,e^{-(X+\theta X')}$, and
--
--   $$
--   \tilde\chi(\rho)=\sup_{X'=X'^\dagger,\ \|X'\|=1}\sqrt{F_{X'}},
--   $$
--
--   $F_{X'}$ the QFI of that family at $\theta=0$ (Section D). The coefficient of $|X'_{ij}|^2$ in (D.3) is $L(p,q)=2(p-q)^2/\big((\ln p-\ln q)^2(p+q)\big)$ for $p\neq q$, with $L(p,p)=p$ (its limit); the pair term of (D.5) is $\tfrac14\cdot4(p-q)^2/\big((\ln p-\ln q)^2(p+q)\big)$, with the limit value $p/2$ at $p=q$.
--
--   $\tilde\chi$ is the factor of the bound $\tau\ge\tau_{\rm Pl}\tilde\chi$ for locally-exact thermalization; all of Appendix D bounds it from below.
--
--   **Formalization Note** The suprema are real suprema of sets that are nonempty in dimension $\ge2$ and bounded. $-\ln\rho$ is the continuous functional calculus `cfc Real.log` with a sign; statements using $\tilde\chi(\rho)$ assume $\rho$ positive definite.
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (7); Supplemental Material D, Eqs. (D.1)–(D.3) and the display defining χ̃(ρ), p. 3, SM 7 (PDF p. 3, 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI

open Matrix

namespace PlanckThermal

/-!
# The locally-exact factor `χ̃`

arXiv:2506.19188v1, Eq. (7), p. 3, and Supplemental Material D, Eqs. (D.1)–(D.3) and the display
defining `χ̃(ρ)`, p. SM 7.

* `F^th_κ(β, H̄)`: the quantum Fisher information of the thermal family `δ ↦ ω(β, H̄ + δκ)` at
  `δ = 0` (Eq. (7)).
* `χ̃(H̄) = sup_{κ = κ†, ‖κ‖ ≠ 0} √(F^th_κ(β, H̄)) / (β‖κ‖)` (Eq. (7)).
* For a full-rank state `ρ = e^{−X}/Tr e^{−X}` (D.1), with `X = −ln ρ`, the exponential family in
  the direction `X'` is `θ ↦ e^{−(X + θX')}/Tr e^{−(X + θX')}`, and
  `χ̃(ρ) = sup_{X' = X'†, ‖X'‖ = 1} √F_{X'}`, `F_{X'}` its quantum Fisher information at `θ = 0`
  (Section D, display after (D.3)).
* `L(p, q) = 2(p − q)² / ((ln p − ln q)² (p + q))` for `p ≠ q`, and `L(p, p) = p` (its limit), the
  coefficient of `|X'_{ij}|²` in (D.3).
* The pair term of the coherent bound (D.5): `(1/4) · 4(p − q)²/((ln p − ln q)²(p + q))`, read as its
  limit `p/2` at `p = q`.

**Formalization Note.** The suprema are real `sSup`s; both sets are nonempty for dimension `≥ 2`
and bounded (the thermal QFI in a unit-seminorm direction is at most `1/4`). `−ln ρ` is
`cfc Real.log` of `ρ` with a sign; the statements that use `χ̃(ρ)` assume `ρ` positive definite.
-/

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Thermal QFI `F^th_κ(β, H̄)`: QFI of `δ ↦ ω(β, H̄ + δκ)` at `δ = 0` (Eq. (7)). -/
noncomputable def thermalQFI (β : ℝ) (Hbar κ : Matrix d d ℂ) : ℝ :=
  qfi (fun δ : ℝ => gibbs β (Hbar + (δ : ℂ) • κ)) 0

/-- `χ̃(H̄) = sup_{κ Hermitian, ‖κ‖ ≠ 0} √(F^th_κ(β, H̄)) / (β ‖κ‖)` (Eq. (7)). -/
noncomputable def chiTildeH (β : ℝ) (Hbar : Matrix d d ℂ) : ℝ :=
  sSup {x : ℝ | ∃ κ : Matrix d d ℂ, κ.IsHermitian ∧ specSeminorm κ ≠ 0 ∧
    x = Real.sqrt (thermalQFI β Hbar κ) / (β * specSeminorm κ)}

/-- The exponential family `θ ↦ e^{−(X + θX')}/Tr e^{−(X + θX')}` (Eq. (D.1)). -/
noncomputable def expFam (X X' : Matrix d d ℂ) (θ : ℝ) : Matrix d d ℂ :=
  gibbs 1 (X + (θ : ℂ) • X')

/-- `χ̃(ρ) = sup_{X' Hermitian, ‖X'‖ = 1} √(F_{X'})`, `F_{X'}` the QFI at `θ = 0` of the exponential
family through `ρ = e^{−X}/Tr e^{−X}` (`X = −ln ρ`) in the direction `X'` (Section D, p. SM 7). -/
noncomputable def chiTildeRho (ρ : Matrix d d ℂ) : ℝ :=
  sSup {x : ℝ | ∃ X' : Matrix d d ℂ, X'.IsHermitian ∧ specSeminorm X' = 1 ∧
    x = Real.sqrt (qfi (expFam (-(cfc Real.log ρ)) X') 0)}

/-- The coefficient `L(p, q) = 2(p − q)²/((ln p − ln q)²(p + q))` of `|X'_{ij}|²` in (D.3), with the
limit value `L(p, p) = p`. -/
noncomputable def Lfun (p q : ℝ) : ℝ :=
  if p = q then p else 2 * (p - q) ^ 2 / ((Real.log p - Real.log q) ^ 2 * (p + q))

/-- The term `(1/4) · 4(p − q)²/((ln p − ln q)²(p + q))` of the coherent bound (D.5), with the limit
value `p/2` at `p = q`. -/
noncomputable def pairTerm (p q : ℝ) : ℝ :=
  if p = q then p / 2 else 1 / 4 * (4 * (p - q) ^ 2 / ((Real.log p - Real.log q) ^ 2 * (p + q)))

end PlanckThermal


