-- Prove2me | Definitions.hex_b3.hex_80.Def_DeFinettiAnyDist_Divergences
-- name    : DeFinettiAnyDist_Divergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:32.250681+00:00
-- url     : https://prove2.me/theorems/b3809df7-78c9-5949-925b-23c7417e9e2c
-- title:
--   Smoothed max-divergence $D^\varepsilon_{\max}$ (trace and purified distance) and hypothesis-testing divergence $D^\varepsilon_H$
-- statement:
--   The quantities of Corollary 2, item 3, with the definitions of the paper's reference [64] (Tomamichel). Logarithms are natural.
--
--   * A subnormalized state is $\tilde\rho\ge0$ with $\operatorname{Tr}\tilde\rho\le1$.
--   * Generalized trace distance: $\bar D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1+\tfrac12|\operatorname{Tr}\rho-\operatorname{Tr}\sigma|$.
--   * Generalized fidelity: $F_*(\rho,\sigma)=(\|\sqrt\rho\sqrt\sigma\|_1+\sqrt{(1-\operatorname{Tr}\rho)(1-\operatorname{Tr}\sigma)})^2$. Purified distance: $P(\rho,\sigma)=\sqrt{1-F_*(\rho,\sigma)}$.
--   * $D_{\max}(\tilde\rho\|\sigma)=\log\inf\{t\ge0:\tilde\rho\le t\sigma\}\in[-\infty,+\infty]$.
--   * $D^\varepsilon_{\max}(\rho\|\sigma)=\inf\{D_{\max}(\tilde\rho\|\sigma):\tilde\rho\text{ subnormalized},\ d(\tilde\rho,\rho)\le\varepsilon\}$, with $d=\bar D$ (trace-distance smoothing) or $d=P$ (purified-distance smoothing).
--   * $D^\varepsilon_H(\rho\|\sigma)=-\log\inf\{\operatorname{Tr}M\sigma:0\le M\le\mathbb 1,\ \operatorname{Tr}M\rho\ge1-\varepsilon\}$.
--
--   **Formalization Note** The values are extended reals: $D_{\max}=+\infty$ when no $t$ exists and $-\infty$ for $\tilde\rho=0$, and $D^\varepsilon_H=+\infty$ when the infimum is $0$. The infima are taken in $[0,\infty]$ before applying the logarithm, so no junk value of a real infimum arises. $\sqrt\rho$ is computed by functional calculus.
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Corollary 2 item 3, pp. 18-19 (definitions of ref. [64])

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic

open Matrix
open scoped ComplexOrder ENNReal

namespace DeFinettiAnyDist

/-!
# Max-divergence, its smoothings, and the hypothesis-testing divergence (Corollary 2, item 3)

arXiv:2609.40343v1, Corollary 2, pp. 18-19, with the definitions of its reference [64]
(Tomamichel, *Quantum Information Processing with Finite Resources*). Natural logarithms.

* Subnormalized states: `ρ̃ ≥ 0`, `Tr ρ̃ ≤ 1` (`IsSubnormalized`).
* Generalized trace distance `D̄(ρ, σ) = ½‖ρ - σ‖_1 + ½|Tr ρ - Tr σ|` (`genTraceDist`).
* Generalized fidelity `F_*(ρ, σ) = (‖√ρ √σ‖_1 + √((1 - Tr ρ)(1 - Tr σ)))²` and purified distance
  `P(ρ, σ) = √(1 - F_*(ρ, σ))` (`genFid`, `purifiedDist`).
* `D_max(ρ̃‖σ) = log inf{t ≥ 0 : ρ̃ ≤ tσ}` (`Dmax`), valued in `[-∞, +∞]` (`+∞` when no `t`
  exists, `-∞` for `ρ̃ = 0`).
* `D^ε_max(ρ‖σ) = inf {D_max(ρ̃‖σ) : ρ̃ subnormalized, d(ρ̃, ρ) ≤ ε}` with `d` the generalized trace
  distance (`DmaxSmoothTD`) or the purified distance (`DmaxSmoothPD`).
* `D^ε_H(ρ‖σ) = -log inf{Tr Mσ : 0 ≤ M ≤ 𝟙, Tr Mρ ≥ 1 - ε}` (`DH`; `+∞` when the infimum is 0).
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subnormalized state: positive semidefinite with `Tr ρ ≤ 1`. -/
def IsSubnormalized (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace.re ≤ 1

/-- Generalized trace distance `½‖ρ - σ‖_1 + ½|Tr ρ - Tr σ|`. -/
noncomputable def genTraceDist (ρ σ : Matrix ι ι ℂ) : ℝ :=
  WHMultiplicativity.schattenNorm 1 (ρ - σ) / 2 + |ρ.trace.re - σ.trace.re| / 2

/-- Matrix square root of a positive semidefinite matrix (continuous functional calculus). -/
noncomputable def msqrt (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt ρ

/-- Generalized fidelity `F_*(ρ, σ) = (‖√ρ √σ‖_1 + √((1 - Tr ρ)(1 - Tr σ)))²`. -/
noncomputable def genFid (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (WHMultiplicativity.schattenNorm 1 (msqrt ρ * msqrt σ) +
    Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))) ^ 2

/-- Purified distance `P(ρ, σ) = √(1 - F_*(ρ, σ))`. -/
noncomputable def purifiedDist (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - genFid ρ σ)

/-- `D_max(ρ̃‖σ) = log inf{t ≥ 0 : ρ̃ ≤ tσ}` (natural logarithm, values in `[-∞, +∞]`). -/
noncomputable def Dmax (ρ σ : Matrix ι ι ℂ) : EReal :=
  ENNReal.log (⨅ (t : ℝ) (_ : 0 ≤ t ∧ ((t : ℂ) • σ - ρ).PosSemidef), ENNReal.ofReal t)

/-- `D^ε_max(ρ‖σ)` smoothed over subnormalized states within generalized trace distance `ε`. -/
noncomputable def DmaxSmoothTD (ε : ℝ) (ρ σ : Matrix ι ι ℂ) : EReal :=
  ⨅ (ρ' : Matrix ι ι ℂ) (_ : IsSubnormalized ρ' ∧ genTraceDist ρ' ρ ≤ ε), Dmax ρ' σ

/-- `D^ε_max(ρ‖σ)` smoothed over subnormalized states within purified distance `ε`. -/
noncomputable def DmaxSmoothPD (ε : ℝ) (ρ σ : Matrix ι ι ℂ) : EReal :=
  ⨅ (ρ' : Matrix ι ι ℂ) (_ : IsSubnormalized ρ' ∧ purifiedDist ρ' ρ ≤ ε), Dmax ρ' σ

/-- `D^ε_H(ρ‖σ) = -log inf{Tr Mσ : 0 ≤ M ≤ 𝟙, Tr Mρ ≥ 1 - ε}` (natural logarithm; `+∞` when the
infimum is `0`). -/
noncomputable def DH (ε : ℝ) (ρ σ : Matrix ι ι ℂ) : EReal :=
  -ENNReal.log (⨅ (M : Matrix ι ι ℂ)
      (_ : M.PosSemidef ∧ ((1 : Matrix ι ι ℂ) - M).PosSemidef ∧ 1 - ε ≤ (M * ρ).trace.re),
      ENNReal.ofReal (M * σ).trace.re)

end DeFinettiAnyDist


