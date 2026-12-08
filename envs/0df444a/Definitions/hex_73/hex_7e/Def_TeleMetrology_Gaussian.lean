-- Prove2me | Definitions.hex_73.hex_7e.Def_TeleMetrology_Gaussian
-- name    : TeleMetrology_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:47.40128+00:00
-- url     : https://prove2.me/theorems/737e0fb6-44bb-518a-89ce-a53e6acefd0b
-- title:
--   Thermal-loss, amplifier and additive-noise Gaussian channels (by their action on characteristic functions)
-- statement:
--   Single-mode Gaussian channels in the convention with vacuum covariance matrix $I/2$ (Eq. (74)), through $\chi_\rho(\alpha)=\operatorname{Tr}(\rho D(\alpha))$ (a zero-mean Gaussian state with covariance matrix $vI$ has $\chi(\alpha)=e^{-v|\alpha|^2}$):
--   * the **thermal-loss channel** ($0\le\eta<1$) and the **amplifier** ($\eta>1$) with thermal noise $\bar n$: $V\mapsto\eta V+|1-\eta|(\bar n+\tfrac12)I$, first moments scaled by $\sqrt\eta$, i.e. $\chi_{\mathcal E(\rho)}(\alpha)=\chi_\rho(\sqrt\eta\,\alpha)\,e^{-|1-\eta|(\bar n+1/2)|\alpha|^2}$;
--   * the **additive-noise channel** $V\mapsto V+wI$: $\chi_{\mathcal E(\rho)}(\alpha)=\chi_\rho(\alpha)e^{-w|\alpha|^2}$.
--   `IsThermalLossOrAmp K η n̄` and `IsAdditiveNoise K w` say that the Kraus operators $K$ define that channel.
--
--   **Formalization Note** The characteristic function determines a trace-class operator, so each predicate fixes the channel on every state and on every ampliated input. The amplitudes are $\sqrt\eta$ and $\sqrt{|1-\eta|}$ as in (74)-(75); the main text's $\eta\hat x+|1-\eta|\hat x_T$ (p. 3) is a notation slip (declared in the theorems that use these channels).
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, p. 3; Eqs. (74), (75), (79), pp. 13-14

import Mathlib
import Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic

/-!
# Thermal-loss, amplifier and additive-noise Gaussian channels

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3,
main text p. 3; Sec. IV, Eqs. (74), (75), (79), pp. 13–14.

A single-mode phase-insensitive Gaussian channel is fixed by its action on first and second
moments of the quadratures `x̂ = (q̂, p̂)`; in the convention with vacuum covariance matrix `I/2`
(Eq. (74)) the thermal-loss channel (`0 ≤ η < 1`) and the amplifier (`η > 1`) act as
`V ↦ ηV + |1 − η|(n̄_T + 1/2)I`, first moments `↦ √η ·`, and the additive-noise channel as
`V ↦ V + wI`, first moments unchanged (p. 14). Equivalently (characteristic function
`χ_ρ(α) = Tr(ρ D(α))`, `D(α) = exp(αa† − ᾱa)`, for which a zero-mean Gaussian state with
covariance matrix `vI` has `χ(α) = e^{−v|α|²}`):

* thermal-loss / amplifier: `χ_{E(ρ)}(α) = χ_ρ(√η α) · e^{−|1−η|(n̄_T + 1/2)|α|²}`;
* additive noise: `χ_{E(ρ)}(α) = χ_ρ(α) · e^{−w|α|²}`.

`IsThermalLossOrAmp K η n̄` and `IsAdditiveNoise K w` say that the Kraus operators `K` define
that channel; the characteristic function determines a trace-class operator, so each predicate
fixes the channel's action on every input state (and therefore on every ampliated input).
-/

noncomputable section

namespace TeleMetrology

/-- `K` are Kraus operators of the single-mode **thermal-loss channel** (`0 ≤ η < 1`) or
**amplifier** (`η > 1`) with gain `η` and thermal photon number `n̄` (Eq. (74)). -/
def IsThermalLossOrAmp (K : ℕ → Matrix (Fock 1) (Fock 1) ℂ) (η nbar : ℝ) : Prop :=
  IsKraus K ∧ ∀ ρ, IsDensityOp ρ → ∀ α : Fin 1 → ℂ,
    charFun (krausApply K ρ) α =
      charFun ρ (fun j => (Real.sqrt η : ℂ) * α j) *
        Complex.exp (-((|1 - η| * (nbar + 1 / 2) * Complex.normSq (α 0) : ℝ) : ℂ))

/-- `K` are Kraus operators of the single-mode **additive-noise channel** `V ↦ V + wI`
(p. 14, Eq. (79)). -/
def IsAdditiveNoise (K : ℕ → Matrix (Fock 1) (Fock 1) ℂ) (w : ℝ) : Prop :=
  IsKraus K ∧ ∀ ρ, IsDensityOp ρ → ∀ α : Fin 1 → ℂ,
    charFun (krausApply K ρ) α =
      charFun ρ α * Complex.exp (-((w * Complex.normSq (α 0) : ℝ) : ℂ))

end TeleMetrology


