-- Prove2me | Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence
-- name    : LeftoverQKD_Divergence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:20.816268+00:00
-- url     : https://prove2.me/theorems/6827098b-23a8-55af-8de9-850bd2c22dd5
-- title:
--   Measured smooth collision divergence $D^{\eta,\mathbb M}_2$ (A6)–(A7) and the Bures seminorm $\|R\|^2_\sigma$ (A8)
-- statement:
--   For a subnormalised distribution $p$ and a nonnegative vector $q$ (A6)
--   $$D^{\eta,\mathrm T}_2(p\|q)=\log_2\inf_{\substack{0\le p'\le p\\ \sum_x(p_x-p'_x)\le\eta}}\sum_x\frac{(p'_x)^2}{q_x},$$
--   with $0/0=0$ and $a/0=+\infty$ for $a>0$. For a subnormalised state $\rho$, a positive operator $\sigma$ and $0\le\eta<\operatorname{Tr}\rho$ (A7)
--   $$D^{\eta,\mathbb M}_2(\rho\|\sigma)=\sup_{\mathcal M\in\mathbb M}D^{\eta,\mathrm T}_2\big(\mathcal M(\rho)\|\mathcal M(\sigma)\big),$$
--   the supremum over all quantum-to-classical measurement channels. For $\sigma>0$ the **Bures norm** is (A8) $\|R\|^2_\sigma=\operatorname{Tr}[R\,\mathcal J^{-1}_\sigma(R)]$ with $\mathcal J_\sigma(B)=\tfrac12(\sigma B+B\sigma)$; for singular $\sigma$, $\|R\|^2_\sigma=\lim_{\tau\downarrow0}\|R\|^2_{\sigma+\tau I}$, possibly infinite.
--
--   **Formalization Note.** Both divergences are `EReal`-valued: the infimum in (A6) is taken in $[0,\infty]$ and then $\log_2$ ($\log_2 0=-\infty$, $\log_2\infty=+\infty$). A quantum-to-classical measurement channel is a POVM $(M_i)_{i<m}$ with any finite number $m$ of outcomes (the published `FuchsVdGraaf.IsPOVM`), sending $\rho$ to $(\operatorname{Tr}M_i\rho)_i$. $\mathcal J^{-1}_\sigma(R)$ is any $B$ with $\mathcal J_\sigma(B)=R$ (unique for $\sigma>0$). The squared seminorm `buresSq` is $\sup_{\tau>0}\|R\|^2_{\sigma+\tau I}$ in $[0,\infty]$; since $\|R\|^2_{\sigma+\tau I}$ increases as $\tau\downarrow0$, this is the limit in (A8), and it equals $\operatorname{Tr}[R\mathcal J_\sigma^{-1}(R)]$ when $\sigma>0$. The variational representation (A9) is [RT26, Theorem 2], quoted by the paper; it is not used as a definition.
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Appendix A.2, Eqs. (A6)–(A8), p. 16

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-!
# Measured smooth collision divergence and the Bures seminorm

Tan, Regula, Tomamichel, arXiv:2609.38306v1, Appendix A.2, Eqs. (A6)–(A8), p. 16.

* (A6) For a subnormalised distribution `p` and a nonnegative vector `q`,
  `D^{η,T}_2(p‖q) = log₂ inf{Σ_x (p'_x)²/q_x : 0 ≤ p' ≤ p, Σ_x (p_x − p'_x) ≤ η}`, with
  `0/0 = 0` and `a/0 = +∞` for `a > 0`.
* (A7) For a subnormalised state `ρ`, a positive operator `σ` and `0 ≤ η < Tr ρ`,
  `D^{η,M}_2(ρ‖σ) = sup_{M ∈ 𝕄} D^{η,T}_2(M(ρ)‖M(σ))`, the supremum over all quantum-to-classical
  measurement channels.
* (A8) For `σ > 0`, the Bures norm `‖R‖²_σ = Tr[R J_σ^{−1}(R)]`, `J_σ(B) = ½(σB + Bσ)`; for singular
  `σ`, `‖R‖²_σ = lim_{τ↓0} ‖R‖²_{σ+τI}`, possibly infinite.

**Formalization Note.**
* `D^{η,T}_2` and `D^{η,M}_2` are `EReal`-valued: the infimum in (A6) is taken in `ℝ≥0∞`
  (`collTerm` encodes `0/0 = 0`, `a/0 = +∞`) and then `log₂` (`log2E`, `log₂ 0 = −∞`, `log₂ ∞ = +∞`).
* A quantum-to-classical measurement channel is a POVM `(M_i)_{i < m}` with finitely many outcomes
  (the published `FuchsVdGraaf.IsPOVM`), sending `ρ` to the vector `(Tr M_i ρ)_i`; the supremum
  ranges over every `m : ℕ` and every POVM with `m` outcomes. The definitions are total; the paper
  uses them for subnormalised `ρ`, positive `σ` and `0 ≤ η < Tr ρ`.
* `J_σ^{−1}(R)` is any `B` with `J_σ(B) = R`; for `σ > 0`, `J_σ` is invertible, so `buresSqAt σ R`
  is `Tr[R J_σ^{−1}(R)]` (a nonnegative real for Hermitian `R`). `buresSq σ R` is the supremum over
  `τ > 0` of `‖R‖²_{σ+τI}`; since `‖R‖²_{σ+τI}` increases as `τ ↓ 0`, this is the limit of (A8), and
  it equals `Tr[R J_σ^{−1}(R)]` when `σ > 0`. It lies in `ℝ≥0∞` (possibly `+∞`).
-/

/-- `a² / q` with `0/0 = 0` and `a²/0 = +∞` for `a ≠ 0`, in `ℝ≥0∞`. -/
noncomputable def collTerm (a q : ℝ) : ℝ≥0∞ :=
  if q = 0 then (if a = 0 then 0 else ⊤) else ENNReal.ofReal (a ^ 2 / q)

/-- **(A6)** `D^{η,T}_2(p‖q) = log₂ inf{Σ_x (p'_x)²/q_x : 0 ≤ p' ≤ p, Σ_x (p_x − p'_x) ≤ η}`. -/
noncomputable def collDivT {ι : Type} [Fintype ι] (η : ℝ) (p q : ι → ℝ) : EReal :=
  log2E (⨅ (p' : ι → ℝ) (_ : (∀ x, 0 ≤ p' x ∧ p' x ≤ p x) ∧ ∑ x, (p x - p' x) ≤ η),
    ∑ x, collTerm (p' x) (q x))

/-- **(A7)** measured smooth collision divergence `D^{η,M}_2(ρ‖σ)`: the supremum over all POVMs
`(M_i)_{i < m}` (every `m : ℕ`) of `D^{η,T}_2((Tr M_i ρ)_i ‖ (Tr M_i σ)_i)`. -/
noncomputable def measCollDiv {d : Type} [Fintype d] [DecidableEq d] (η : ℝ)
    (ρ σ : Matrix d d ℂ) : EReal :=
  ⨆ (m : ℕ) (M : Fin m → Matrix d d ℂ) (_ : FuchsVdGraaf.IsPOVM M),
    collDivT η (fun i => (M i * ρ).trace.re) (fun i => (M i * σ).trace.re)

/-- `J_σ(B) = ½(σB + Bσ)`. -/
noncomputable def buresJ {d : Type} [Fintype d] (σ B : Matrix d d ℂ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (σ * B + B * σ)

/-- `Tr[R J_σ^{−1}(R)]` (A8) for invertible `J_σ` (i.e. `σ > 0`): the infimum over all `B` with
`J_σ(B) = R` (a single `B` when `σ > 0`). -/
noncomputable def buresSqAt {d : Type} [Fintype d] (σ R : Matrix d d ℂ) : ℝ≥0∞ :=
  ⨅ (B : Matrix d d ℂ) (_ : buresJ σ B = R), ENNReal.ofReal (R * B).trace.re

/-- **Squared Bures seminorm** `‖R‖²_σ` (A8), extended to singular `σ ≥ 0` by
`‖R‖²_σ = lim_{τ↓0} ‖R‖²_{σ+τI} = sup_{τ>0} ‖R‖²_{σ+τI}` (possibly `+∞`). -/
noncomputable def buresSq {d : Type} [Fintype d] [DecidableEq d] (σ R : Matrix d d ℂ) : ℝ≥0∞ :=
  ⨆ (τ : ℝ) (_ : 0 < τ), buresSqAt (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) R

end LeftoverQKD


