-- Prove2me | Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
-- name    : AdessoDattaDiscord_GaussianDiscord
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:41.692595+00:00
-- url     : https://prove2.me/theorems/55d2c397-8300-58d9-aab8-0b8bc1114b68
-- title:
--   The entropy function $f$, Gaussian seeds, the conditional CM $\varepsilon$, and the Gaussian discord $\mathcal D^{\leftarrow}$ and classical correlation $\mathcal J^{\leftarrow}$
-- statement:
--   1. $f(x)=\frac{x+1}{2}\log\frac{x+1}{2}-\frac{x-1}{2}\log\frac{x-1}{2}$ (natural logarithm, $f(1)=0$). The entropy of a Gaussian state with symplectic eigenvalues $\nu_i$ is $\sum_if(\nu_i)$: $f(\sqrt{\det\sigma})$ for one mode, $f(\nu_-)+f(\nu_+)$ for two.
--   2. A **seed** is a physical one-mode CM $\sigma_0$ ($\sigma_0$ symmetric, $\sigma_0+iJ\ge0$), the CM of the generally mixed state $\Pi^0_B$ of a Gaussian POVM on $B$; it is **pure** if moreover $\det\sigma_0=1$.
--   3. The conditional CM of $A$ after measuring $B$ is $\varepsilon=\alpha-\gamma(\beta+\sigma_0)^{-1}\gamma^T$.
--   4. $\mathcal D^{\leftarrow}(\sigma)=f(\sqrt B)-f(\nu_-)-f(\nu_+)+\inf_{\sigma_0}f(\sqrt{\det\varepsilon})$ and $\mathcal J^{\leftarrow}(\sigma)=f(\sqrt A)-\inf_{\sigma_0}f(\sqrt{\det\varepsilon})$, the infimum over **all** seeds (mixed included).
--   5. $\mathcal D^{\rightarrow}(\sigma)=\mathcal D^{\leftarrow}$ of $\sigma$ with $A$ and $B$ exchanged.
--
--   **Formalization Note** The infimum is a real `sInf`; for a physical two-mode $\sigma$ the set is nonempty ($\sigma_0=\mathbb 1$) and bounded below by $f(1)=0$, since $\det\varepsilon\ge1$.
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Gaussian quantum discord, p. 2 (Eqs. (1), (3))

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix

/-!
# The entropy function `f`, Gaussian seeds, the conditional CM and the Gaussian discord

Adesso, Datta, arXiv:1003.4979v2, pp. 1-2 (Eqs. (1), (3)).

* `entropyF x = ((x+1)/2) log((x+1)/2) − ((x−1)/2) log((x−1)/2)` (natural logarithm; `f(1) = 0`
  through Mathlib's `log 0 = 0`). The entropy of an `n`-mode Gaussian state is `Σᵢ f(νᵢ)`; for one
  mode `f(√det σ)`, for two modes `f(ν₋) + f(ν₊)`.
* `IsSeedCM σ₀`: a physical one-mode CM (`σ₀` symmetric, `σ₀ + iJ ≥ 0`), the CM of the generally
  mixed seed `Π⁰_B` of a Gaussian POVM on `B`; `IsPureSeed σ₀`: in addition `det σ₀ = 1`.
* `condCM σ σ₀ = ε = α − γ(β + σ₀)⁻¹γᵀ`, the conditional CM of `A` after the measurement.
* `condEntropyInf σ = inf_{σ₀ seed} f(√det ε)`, over **all** seeds, mixed included.
* `gaussianDiscord σ = D←(σ) = S(β) − S(σ) + inf_{σ₀} S(ε)` and
  `gaussianClassicalCorr σ = J←(σ) = S(α) − inf_{σ₀} S(ε)` (measuring `B`, keeping `A`);
  `gaussianDiscordRev σ = D→(σ)`: the same with the roles of `A` and `B` swapped.
-/

noncomputable section

namespace AdessoDattaDiscord

open Matrix
open scoped ComplexOrder

/-- `f(x) = ((x+1)/2) log((x+1)/2) − ((x−1)/2) log((x−1)/2)` (nats). -/
def entropyF (x : ℝ) : ℝ :=
  ((x + 1) / 2) * Real.log ((x + 1) / 2) - ((x - 1) / 2) * Real.log ((x - 1) / 2)

/-- Physical one-mode seed CM (generally mixed): symmetric with `σ₀ + iJ ≥ 0`. -/
def IsSeedCM (σ₀ : CM1) : Prop :=
  σ₀.IsSymm ∧ (cplx σ₀ + Complex.I • cplx J2).PosSemidef

/-- Pure one-mode seed CM: physical with `det σ₀ = 1`. -/
def IsPureSeed (σ₀ : CM1) : Prop := IsSeedCM σ₀ ∧ σ₀.det = 1

/-- The conditional CM `ε = α − γ(β + σ₀)⁻¹γᵀ` of mode `A` after a Gaussian measurement of `B`
with seed `σ₀`. -/
def condCM (σ : CM 2) (σ₀ : CM1) : CM1 :=
  block σ 0 0 - block σ 0 1 * (block σ 1 1 + σ₀)⁻¹ * (block σ 0 1)ᵀ

/-- `inf_{σ₀} S(ε) = inf_{σ₀} f(√det ε)` over all physical one-mode seed CMs (mixed included). -/
def condEntropyInf (σ : CM 2) : ℝ :=
  sInf {x | ∃ σ₀ : CM1, IsSeedCM σ₀ ∧ x = entropyF (Real.sqrt (condCM σ σ₀).det)}

/-- `S(σ) = f(ν₋) + f(ν₊)` for a two-mode CM. -/
def gaussEntropy2 (σ : CM 2) : ℝ := entropyF (nuMinus σ) + entropyF (nuPlus σ)

/-- Gaussian quantum discord `D←(σ) = S(β) − S(σ) + inf_{σ₀} S(ε)` (measurement on `B`). -/
def gaussianDiscord (σ : CM 2) : ℝ :=
  entropyF (Real.sqrt (invB σ)) - gaussEntropy2 σ + condEntropyInf σ

/-- Gaussian one-way classical correlation `J←(σ) = S(α) − inf_{σ₀} S(ε)`. -/
def gaussianClassicalCorr (σ : CM 2) : ℝ :=
  entropyF (Real.sqrt (invA σ)) - condEntropyInf σ

/-- `D→(σ)`: the Gaussian discord with the roles of `A` and `B` exchanged (measurement on `A`). -/
def gaussianDiscordRev (σ : CM 2) : ℝ := gaussianDiscord (swapModes σ)

end AdessoDattaDiscord


