-- Prove2me | Definitions.hex_3a.hex_f9.Def_EqTransfers_Mediated
-- name    : EqTransfers_Mediated
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:13.409203+00:00
-- url     : https://prove2.me/theorems/3af94803-ab46-51e4-bf8a-d56eeb0b36df
-- title:
--   Binding-offer mechanism: v_i, ṽ_i, M-SETE, CM-SETE and the induced augmented games
-- statement:
--   1. $v_i=\min_{\hat\pi_{-i}\in\times_{j\ne i}\Delta_{A_j}}\max_{\hat\pi_i\in\Delta_{A_i}}\mathbb E_{\hat a\sim\hat\pi}[U_i(\hat a)]$ (`indepValue`).
--   2. $\tilde v_i=\min_{\hat\pi_{-i}\in\Delta_{A_{-i}}}\max_{\hat\pi_i}\mathbb E[U_i]$ (7.4), with $\hat\pi_{-i}$ a possibly correlated lottery on $A_{-i}$ (`corrValue`).
--   3. **M-SETE** (Definition 7.1): a profile $\pi$ and $\tau\in\mathbb R^N$ with $\sum_i\tau_i=0$ (7.1) and $\mathbb E_{a\sim\pi}[U_i(a)]-\tau_i\ge v_i$ (7.2).
--   4. **CM-SETE** (Definition 7.4): (7.1) together with (7.5), $\mathbb E_\pi[U_i]-\tau_i\ge\tilde v_i$.
--   5. **Binding-offer game** (pp. 21–22, Figure 3). Each player either accepts $(\pi,\tau)$, which binds it to pay $\tau_i$ and play $\pi_i$, or declines and plays any $\sigma_i\in\Delta_{A_i}$. After a unilateral decline by $i$ the others play a punishing profile. A minimax punishment system attains $v_i$ for every $i$. All-accept is a Nash equilibrium (`IsBindingOfferNE`) when no player gains by declining with any $\sigma_i$.
--   6. **Correlated variant.** The punishment after a decline by $i$ is a lottery on $A_{-i}$ attaining $\tilde v_i$ (`IsCorrBindingOfferNE`).
--
--   **Formalization Note** The min/max are written as $\inf$/$\sup$ over the compact sets of lotteries. The values are bounded, so these are attained and equal the paper's min/max. The opponents' product profile in $v_i$ is a full profile whose $i$-th coordinate is ignored. Only the all-accept profile and its unilateral deviations are modelled, which is all a Nash equilibrium refers to.
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Section 7: (7.1)–(7.2), Definition 7.1, p. 21; Figure 3, p. 20; (7.4)–(7.5), Definition 7.4, p. 23

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

/-!
# The binding-offer mechanism: v_i, ṽ_i, M-SETE, CM-SETE and the induced augmented games

Liu, Farina and Ozdaglar, *Equilibrium with Internal Transfers*, arXiv:2606.20960v1, Section 7:
(7.1)–(7.2) and Definition 7.1 (p. 21), Figure 3 (p. 20), (7.4)–(7.5) and Definition 7.4 (p. 23).

**Formalization Note.**
* `indepValue u i = v_i = min_{π̂_{-i} ∈ ×_{j≠i} Δ_{A_j}} max_{π̂_i ∈ Δ_{A_i}} E_{â∼π̂}[U_i(â)]`
  (p. 21). The opponents' product profile `π̂_{-i}` is a full mixed profile `ρ` whose `i`-th
  coordinate is ignored (`Function.update ρ i σ` replaces it). The `min`/`max` are written as
  `⨅`/`⨆` over the compact sets of lotteries; the values are bounded, so these are the
  infimum/supremum, attained by compactness (they are the paper's `min`/`max`).
* `corrValue u i = ṽ_i = min_{π̂_{-i} ∈ Δ_{A_{-i}}} max_{π̂_i ∈ Δ_{A_i}} E[U_i]` (7.4), with
  `π̂_{-i}` a (possibly correlated) lottery on `A_{-i} = ∀ j : {j // j ≠ i}, S j`; `joinAction i a c`
  is the joint action `(a, c)`.
* M-SETE (Definition 7.1): `π` a profile, `τ ∈ ℝ^N` arbitrary reals with `∑_i τ_i = 0` (7.1) and
  `E_{a∼π}[U_i(a)] − τ_i ≥ v_i` (7.2). CM-SETE (Definition 7.4): (7.1) and (7.5) with `ṽ_i`.
* The augmented game induced by the binding-offer mechanism (pp. 21–22, Figure 3): the mediator
  announces `(π, τ)`; each player accepts (then pays `τ_i` and plays `a_i ∼ π_i`, binding) or
  declines and plays any `σ_i ∈ Δ_{A_i}`. After a unilateral decline by `i` the others play the
  punishment `pun i` (a profile of the others; coordinate `i` ignored). A punishment system is
  minimax (`IsMinimaxPunishment`) when every `pun i` attains `v_i`:
  `max_{σ_i} E[U_i(σ_i, pun_{-i})] = v_i`. Player `i`'s payoff when everybody else accepts is
  `E_π[U_i] − τ_i` if `i` accepts (`none`) and `E_{σ_i × pun_{-i}}[U_i]` if `i` declines and
  plays `σ_i` (`some σ_i`). `IsBindingOfferNE` says that the all-accept profile is a Nash
  equilibrium: no player gains by a unilateral deviation, i.e. by declining with any `σ_i`
  (once accepted, the offer binds both the payment and the strategy, so declining is the only
  unilateral deviation). Profiles with two or more decliners are not needed for this.
* The correlated variant (Theorem 7.6) is the same game in which the punishment `cpun i` after a
  decline by `i` is a lottery on `A_{-i}` (`IsCorrMinimaxPunishment`, attaining `ṽ_i`).
-/

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- `v_i = min_{π̂_{-i}} max_{π̂_i} E_{â∼π̂}[U_i(â)]` over independent mixed strategies (p. 21). -/
noncomputable def indepValue (u : Fin N → (∀ i, S i) → ℝ) (i : Fin N) : ℝ :=
  ⨅ ρ : {ρ : (∀ j, S j → ℝ) // AGT.IsMixedProfile ρ},
    ⨆ σ : {σ : S i → ℝ // AGT.IsLottery σ},
      AGT.expectedPayoff u (Function.update ρ.1 i σ.1) i

/-- The joint action whose `i`-th coordinate is `a` and whose other coordinates are `c`. -/
def joinAction (i : Fin N) (a : S i) (c : ∀ j : {j : Fin N // j ≠ i}, S j) : ∀ j, S j :=
  fun j => if h : j = i then cast (congrArg S h.symm) a else c ⟨j, h⟩

/-- `E_{â_i∼σ, â_{-i}∼ρ}[U_i(â)]` for a lottery `ρ` on `A_{-i}` (possibly correlated). -/
def corrPayoff (u : Fin N → (∀ i, S i) → ℝ) (i : Fin N) (σ : S i → ℝ)
    (ρ : (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ) : ℝ :=
  ∑ c, ρ c * ∑ a, σ a * u i (joinAction i a c)

/-- `ṽ_i = min_{π̂_{-i} ∈ Δ_{A_{-i}}} max_{π̂_i ∈ Δ_{A_i}} E_{â∼π̂}[U_i(â)]` (7.4). -/
noncomputable def corrValue (u : Fin N → (∀ i, S i) → ℝ) (i : Fin N) : ℝ :=
  ⨅ ρ : {ρ : (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ // AGT.IsLottery ρ},
    ⨆ σ : {σ : S i → ℝ // AGT.IsLottery σ}, corrPayoff u i σ.1 ρ.1

/-- Mediated SETE (Definition 7.1, p. 21): (7.1) `∑_i τ_i = 0` and (7.2)
`E_{a∼π}[U_i(a)] − τ_i ≥ v_i` for every `i`. -/
def IsMSETE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ) : Prop :=
  AGT.IsMixedProfile π ∧ ∑ i, τ i = 0 ∧
    ∀ i, indepValue u i ≤ AGT.expectedPayoff u π i - τ i

/-- Correlated Mediated SETE (Definition 7.4, p. 23): (7.1) and (7.5)
`E_{a∼π}[U_i(a)] − τ_i ≥ ṽ_i` for every `i`. -/
def IsCMSETE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ) : Prop :=
  AGT.IsMixedProfile π ∧ ∑ i, τ i = 0 ∧
    ∀ i, corrValue u i ≤ AGT.expectedPayoff u π i - τ i

/-- A minimax punishment system: after a decline by `i`, the others play the independent
profile `pun i` (coordinate `i` ignored), which attains `v_i`. -/
def IsMinimaxPunishment (u : Fin N → (∀ i, S i) → ℝ) (pun : Fin N → (∀ j, S j → ℝ)) : Prop :=
  ∀ i, AGT.IsMixedProfile (pun i) ∧
    (⨆ σ : {σ : S i → ℝ // AGT.IsLottery σ},
      AGT.expectedPayoff u (Function.update (pun i) i σ.1) i) = indepValue u i

/-- Player `i`'s payoff in the binding-offer game when every other player accepts: `none` =
`i` accepts (pays `τ_i`, plays `π_i`); `some σ` = `i` declines and plays `σ` against `pun i`. -/
def boPayoff (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ)
    (pun : Fin N → (∀ j, S j → ℝ)) (i : Fin N) : Option (S i → ℝ) → ℝ
  | none => AGT.expectedPayoff u π i - τ i
  | some σ => AGT.expectedPayoff u (Function.update (pun i) i σ) i

/-- All players accepting `(π, τ)` is a Nash equilibrium of the augmented game induced by the
binding-offer mechanism with punishments `pun`: no player gains by declining and playing any
mixed strategy. -/
def IsBindingOfferNE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ)
    (pun : Fin N → (∀ j, S j → ℝ)) : Prop :=
  ∀ i (d : Option (S i → ℝ)), (∀ σ, d = some σ → AGT.IsLottery σ) →
    boPayoff u π τ pun i d ≤ boPayoff u π τ pun i none

/-- A correlated minimax punishment system: after a decline by `i`, the others play the lottery
`cpun i` on `A_{-i}`, which attains `ṽ_i`. -/
def IsCorrMinimaxPunishment (u : Fin N → (∀ i, S i) → ℝ)
    (cpun : ∀ i : Fin N, (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ) : Prop :=
  ∀ i, AGT.IsLottery (cpun i) ∧
    (⨆ σ : {σ : S i → ℝ // AGT.IsLottery σ}, corrPayoff u i σ.1 (cpun i)) = corrValue u i

/-- Player `i`'s payoff in the correlated binding-offer game when every other player accepts. -/
def cboPayoff (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ)
    (cpun : ∀ i : Fin N, (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ) (i : Fin N) :
    Option (S i → ℝ) → ℝ
  | none => AGT.expectedPayoff u π i - τ i
  | some σ => corrPayoff u i σ (cpun i)

/-- All players accepting `(π, τ)` is a Nash equilibrium of the augmented game in which the
continuation after a decline may be correlated (`cpun`). -/
def IsCorrBindingOfferNE (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ)
    (cpun : ∀ i : Fin N, (∀ j : {j : Fin N // j ≠ i}, S j) → ℝ) : Prop :=
  ∀ i (d : Option (S i → ℝ)), (∀ σ, d = some σ → AGT.IsLottery σ) →
    cboPayoff u π τ cpun i d ≤ cboPayoff u π τ cpun i none

end EqTransfers


