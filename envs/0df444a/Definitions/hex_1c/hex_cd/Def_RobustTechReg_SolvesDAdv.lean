-- Prove2me | Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv
-- name    : RobustTechReg_SolvesDAdv
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:02.463585+00:00
-- url     : https://prove2.me/theorems/1ccd068a-db53-5d42-bdcc-014990e70bdd
-- title:
--   Adversarial selection (L-ADV)/(D-ADV)/ASSL, undominated stopping rules (Definition 5)
-- statement:
--   Online Appendix VI.2 (pp. 25–26): with $O(\varphi,\mathcal F,U)$ the set of solutions of (O), (L-ADV) is $\sup_\varphi\inf_{\mathcal F,\ell\in O(\varphi,\mathcal F,U)}E[V(\mu_\ell,\ell)]$ and (D-ADV) adds $\inf_{U\in\mathcal U}$; dominance under adversarial selection (ASSL) compares $\inf_{\ell\in O(\cdot)}E[V(\mu_\ell,\ell)]$. Online Appendix IV.4 (p. 21), **Definition 5**: $\mathrm{DOM}[f]=\{(\mu,l): l<\arg\max_{s\ge l}f(\mu,s)\}$; an $\mathcal F$-stopping level $\ell$ is undominated if $P((\mu_\ell,\ell)\in\mathrm{DOM}[U_\varphi])=0$; $\mathrm{USR}[U_\varphi,\mathcal F]$ is the set of such levels. Quasiconcavity of $U(\mu,\cdot)$ on $\mathcal L$: $U(\mu,y)\ge\min(U(\mu,x),U(\mu,z))$ for $x\le y\le z$ in $\mathcal L$.
--
--   **Formalization Note** $(\mu,l)\in\mathrm{DOM}[U_\varphi]$ is read as: some level $s>l$ has $U_\varphi(\mu,s)>U_\varphi(\mu,l)$. When (O) has no solution the adversarial payoff is $0$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix IV.4, pp. 20–22; VI.2, pp. 25–26

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

open Classical in
/-- The principal's payoff when nature also selects among the agent's optimal stopping levels
(Online Appendix VI.2, p. 25): `inf_{ℓ* ∈ O(φ,F,U)} E[V(µ_{ℓ*}, ℓ*)]` (`0`, no development, if (O) has no solution). -/
noncomputable def advOutcome (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) : EReal :=
  if ∃ ℓ, IsOpt S F u φ ℓ then
    ⨅ ℓ ∈ {ℓ | IsOpt S F u φ ℓ}, ((payVal M F.F M.v ℓ : ℝ) : EReal)
  else 0

/-- `φ` solves **(L-ADV)** for the known preference `U` (Online Appendix VI.2, p. 25). -/
def SolvesLAdv (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' →
    (⨅ F : Learning S, advOutcome S F u φ') ≤ ⨅ F : Learning S, advOutcome S F u φ

/-- `φ` solves **(D-ADV)** (Online Appendix VI.2, p. 25). -/
def SolvesDAdv (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' →
    (⨅ F : Learning S, ⨅ u ∈ AgentPrefs M.v, advOutcome S F u φ') ≤
      ⨅ F : Learning S, ⨅ u ∈ AgentPrefs M.v, advOutcome S F u φ

/-- **Dominance under adversarial selection of stopping levels (ASSL)** (Online Appendix VI.2,
p. 26). -/
def DominatesASSL (S : Setting M L) (φ φ' : L.Lvl → Ω → EReal) : Prop :=
  (∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, advOutcome S F u φ' ≤ advOutcome S F u φ) ∧
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v, advOutcome S F u φ' < advOutcome S F u φ

/-- `φ` is undominated under ASSL. -/
def UndominatedASSL (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ¬ ∃ φ', InPhi S φ' ∧ DominatesASSL S φ' φ

/-- **Definition 5** (Undominated stopping rules, Online Appendix IV.4, p. 21), for the net indirect
utility `U_φ(µ, l) = U(µ, l) − φ_l`: the `F`-stopping level `ℓ` is undominated if
`P((µ_ℓ, ℓ) ∈ DOM[U_φ]) = 0`, where `(µ, l) ∈ DOM[U_φ]` iff `l < argmax_{s ≥ l} U_φ(µ, s)`, i.e. some
higher level `s > l` is strictly better at the belief `µ`. `USR[U_φ, F]` is the set of such `ℓ`. -/
def IsUndominatedStop (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F.F ℓ ∧
    M.P {ω | ∃ s : L.Lvl, ℓ ω < s ∧
      ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω <
        ((u.ind (belief M F.F ℓ ω) s : ℝ) : EReal) - φ s ω} = 0

/-- `f` is **quasiconcave** on the set of levels `s`: `f(y) ≥ min(f(x), f(z))` whenever
`x ≤ y ≤ z` in `s` (for an interval this is quasiconcavity; for a discrete `L`, single-peakedness). -/
def IsQuasiconcaveOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

/-- `inf_{F ∈ 𝓕, U ∈ 𝒰, ℓ ∈ USR[U_φ, F]} E[V(µ_ℓ, ℓ)]` for a set `𝒰` of agent preferences
(Online Appendix IV.4, p. 22). -/
noncomputable def usrWorst (S : Setting M L) (𝒰 : Set StatePayoff) (φ : L.Lvl → Ω → EReal) :
    EReal :=
  ⨅ F : Learning S, ⨅ u ∈ 𝒰, ⨅ ℓ ∈ {ℓ | IsUndominatedStop S F u φ ℓ},
    ((payVal M F.F M.v ℓ : ℝ) : EReal)

/-- `φ` solves `sup_{φ ∈ Φ} inf_{F, U ∈ 𝒰, ℓ ∈ USR[U_φ,F]} E[V(µ_ℓ, ℓ)]` (Proposition 7). -/
def SolvesUSR (S : Setting M L) (𝒰 : Set StatePayoff) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' → usrWorst S 𝒰 φ' ≤ usrWorst S 𝒰 φ

end RobustTechReg


