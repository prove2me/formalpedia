-- Prove2me | Definitions.hex_c3.hex_7e.Def_AdessoDattaDiscord_Unrestricted
-- name    : AdessoDattaDiscord_Unrestricted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:04.636478+00:00
-- url     : https://prove2.me/theorems/c37ee55a-176c-52b6-a1a7-14ba8f0ce456
-- title:
--   Unrestricted quantum discord and one-way classical correlation of two-oscillator states (Eq. (1)), and Gaussian states with a given CM
-- statement:
--   States of two oscillators are density operators on the two-mode Fock space (published Giorda–Paris layer). For a POVM $\{\Pi_i\}_{i\in\mathbb N}$ on mode $B$ ($\Pi_i\ge0$, $\sum_i\Pi_i=\mathbb 1$), let $p_i=\mathrm{Tr}[\varrho_{AB}(\mathbb 1\otimes\Pi_i)]$ and $\varrho_{A|i}$ the normalized conditional state of $A$. With $S$ the von Neumann entropy in nats,
--   $$\mathcal D^{\leftarrow}(\varrho_{AB})=S(\varrho_B)-S(\varrho_{AB})+\inf_{\{\Pi_i\}}\sum_ip_iS(\varrho_{A|i}),\qquad \mathcal J^{\leftarrow}(\varrho_{AB})=S(\varrho_A)-\inf_{\{\Pi_i\}}\sum_ip_iS(\varrho_{A|i}).$$
--   $\varrho$ is a **Gaussian state with CM $\sigma$** (vacuum $\mathbb 1$) if it is a Gaussian density operator whose covariance in the published vacuum-$\mathbb 1/2$ convention is $\sigma/2$.
--
--   **Formalization Note** Entropies take values in $[0,\infty]$ and are converted to reals; for Gaussian states every entropy here is finite (the trivial POVM bounds the infimum by $S(\varrho_A)$).
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Quantum discord, Eq. (1), p. 1

import Mathlib
import Definitions.hex_e2.hex_ea.Def_QAlgorithms_Papers_Independent_Advance50_P48
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix

/-!
# Unrestricted quantum discord of two-oscillator states (Eq. (1)) and Gaussian states with a CM

Adesso, Datta, arXiv:1003.4979v2, p. 1 (Eq. (1)); used only by the milestone
"Eq. (5) states: unrestricted discord (p. 4)".

State-level objects are the published Giorda–Paris layer (`Advance50.P48`, built on
`Dependency50.P33`, `Frontier18.P07`, `Frontier30.P14`): two-oscillator kernels on the Fock basis
`ℕ × ℕ` (first factor `A`, second `B`), density operators (`IsDensity`), the von Neumann entropy
in nats (`extendedEntropyNats`, values in `[0, ∞]`), partial traces, the Born weight
`p = Tr[ρ(𝟙 ⊗ E)]` (`bornDensity`) and the normalized conditional state of `A`
(`posteriorDensity`).

* `POVM1`: a POVM on mode `B` with countably many outcomes `Π_i`: every `Π_i ≥ 0` and
  `Σᵢ Π_i = 𝟙` (weakly, on every finitely supported vector).
* `povmCondEntropy ρ Π = Σᵢ pᵢ S(ρ_{A|i})`; `unrestrictedCondInf ρ` its infimum over all POVMs.
* `discordUnrestricted ρ = S(ρ_B) − S(ρ_AB) + inf_Π Σᵢ pᵢ S(ρ_{A|i})` and
  `classicalCorrUnrestricted ρ = S(ρ_A) − inf_Π Σᵢ pᵢ S(ρ_{A|i})` (Eq. (1)).
* `IsGaussianWithCM ρ σ`: `ρ` is a Gaussian density operator whose CM, in this paper's convention
  (vacuum `𝟙`), is `σ`; the published `GaussianTwo` uses vacuum `𝟙/2`, so its covariance is `σ/2`
  (same quadrature order `(x̂_A, p̂_A, x̂_B, p̂_B)` and the same `Ω`).
-/

noncomputable section

namespace AdessoDattaDiscord

open QAlgorithms.Papers.Independent.Advance50.P48 (OneKernel TwoKernel GaussianTwo bornDensity
  posteriorDensity)
open QAlgorithms.Papers.Independent.Frontier18.P07 (extendedEntropyNats)
open QAlgorithms.Papers.Independent.Frontier30.P14 (partialLeft partialRight)
open scoped ENNReal

/-- A POVM on one oscillator with countably many outcomes: positive effects summing to `𝟙`. -/
structure POVM1 where
  /-- The effect `Π_i` (Fock-basis kernel). -/
  effect : ℕ → OneKernel
  /-- Every `Π_i` is positive: all finite quadratic forms are real and non-negative. -/
  positive : ∀ (i : ℕ) (s : Finset ℕ) (z : ℕ → ℂ),
    (∑ m ∈ s, ∑ k ∈ s, star (z m) * effect i m k * z k).im = 0 ∧
    0 ≤ (∑ m ∈ s, ∑ k ∈ s, star (z m) * effect i m k * z k).re
  /-- `Σᵢ Π_i = 𝟙` weakly on finitely supported vectors. -/
  complete : ∀ (s : Finset ℕ) (z : ℕ → ℂ),
    HasSum (fun i => ∑ m ∈ s, ∑ k ∈ s, star (z m) * effect i m k * z k)
      (∑ m ∈ s, star (z m) * z m)

/-- `Σᵢ pᵢ S(ρ_{A|i})` for the POVM `M = (Πᵢ)` on `B`, `pᵢ = Tr[ρ(𝟙 ⊗ Πᵢ)]`. -/
def povmCondEntropy (ρ : TwoKernel) (M : POVM1) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (bornDensity ρ (M.effect i)) *
    extendedEntropyNats (posteriorDensity ρ (M.effect i))

/-- `inf_{Π} Σᵢ pᵢ S(ρ_{A|i})` over all POVMs on `B`. -/
def unrestrictedCondInf (ρ : TwoKernel) : ℝ≥0∞ := ⨅ M : POVM1, povmCondEntropy ρ M

/-- The quantum discord `D←(ρ) = S(ρ_B) − S(ρ_AB) + inf_Π Σᵢ pᵢ S(ρ_{A|i})` (Eq. (1)). -/
def discordUnrestricted (ρ : TwoKernel) : ℝ :=
  (extendedEntropyNats (partialLeft ρ)).toReal - (extendedEntropyNats ρ).toReal +
    (unrestrictedCondInf ρ).toReal

/-- The one-way classical correlation `J←(ρ) = S(ρ_A) − inf_Π Σᵢ pᵢ S(ρ_{A|i})` (Eq. (1)). -/
def classicalCorrUnrestricted (ρ : TwoKernel) : ℝ :=
  (extendedEntropyNats (partialRight ρ)).toReal - (unrestrictedCondInf ρ).toReal

/-- `ρ` is a Gaussian density operator with CM `σ` (vacuum `𝟙`), i.e. covariance `σ/2` in the
published vacuum-`𝟙/2` convention, for some first moments `d`. -/
def IsGaussianWithCM (ρ : TwoKernel) (σ : CM 2) : Prop :=
  ∃ d : Fin 2 × Fin 2 → ℝ, GaussianTwo ρ d ((1 / 2 : ℝ) • σ)

end AdessoDattaDiscord


