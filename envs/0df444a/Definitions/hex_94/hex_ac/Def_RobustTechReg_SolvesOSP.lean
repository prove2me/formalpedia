-- Prove2me | Definitions.hex_94.hex_ac.Def_RobustTechReg_SolvesOSP
-- name    : RobustTechReg_SolvesOSP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:18.626539+00:00
-- url     : https://prove2.me/theorems/94ac2cfb-6fd9-5345-bdff-8fc3476d207c
-- title:
--   The perturbed stopping problem (OSP-$\varepsilon$)
-- statement:
--   In the proof of Lemma 5 (pp. 60–61), for a $\mathcal G$-stopping level $\ell_0$ and an event $A_1$, (OSP-$\varepsilon$) is $\sup_{s\ge\ell_0}E[V(\theta,s)1\{Z^\varepsilon=0\}]$ over $\mathcal G$-stopping levels $s\ge\ell_0$, where $Z^\varepsilon=1\{\omega\in A_1,\nu=1\}$ for a Bernoulli($\varepsilon$) variable $\nu$ independent of everything else, so that the objective is $E[V(\theta,s)]-\varepsilon E[V(\theta,s)1_{A_1}]$. A solution is **latest** if every other solution is a.s. below it.
--
--   **Formalization Note** The objective is written in the closed form derived on p. 61.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, pp. 60–62

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- The objective of the perturbed stopping problem **(OSP-ε)** of the proof of Lemma 5
(Appendix A.4, pp. 60–61): `f(ε, s) = E[V(θ,s)·1{Z^ε = 0}] = E[V(θ,s)] − ε·E[V(θ,s)·1_{A₁}]`,
where `Z^ε = 1{ω ∈ A₁, ν = 1}` for a Bernoulli(`ε`) variable `ν` independent of the state and the
principal's information.

**Formalization Note** The objective is written in the closed form the paper derives (p. 61), so the
auxiliary `ν` is not needed. The event `A₁` is any measurable event (in the proof,
`A₁* = {φ_{ℓ₀} < φ_{ℓ̄}} ∩ {θ = 1}`). -/
noncomputable def ospObj (M : Model Ω) (A : Set Ω) (ε : ℝ) (s : Ω → L.Lvl) : ℝ :=
  ∫ ω, M.v.atState (M.θ ω) (s ω) ∂M.P - ε * ∫ ω in A, M.v.atState (M.θ ω) (s ω) ∂M.P

/-- `s` solves **(OSP-ε)**: `sup_{s ≥ ℓ₀} f(ε, s)` over `G`-stopping levels `s ≥ ℓ₀`
(Appendix A.4, p. 61; Online Appendix I.1). -/
def SolvesOSP (S : Setting M L) (A : Set Ω) (ε : ℝ) (ℓ₀ s : Ω → L.Lvl) : Prop :=
  IsStopLevel S.G s ∧ (∀ᵐ ω ∂M.P, ℓ₀ ω ≤ s ω) ∧
    ∀ s', IsStopLevel S.G s' → (∀ᵐ ω ∂M.P, ℓ₀ ω ≤ s' ω) → ospObj M A ε s' ≤ ospObj M A ε s

/-- `s` is the **latest** solution of (OSP-ε). -/
def IsLatestOSP (S : Setting M L) (A : Set Ω) (ε : ℝ) (ℓ₀ s : Ω → L.Lvl) : Prop :=
  SolvesOSP S A ε ℓ₀ s ∧ ∀ s', SolvesOSP S A ε ℓ₀ s' → ∀ᵐ ω ∂M.P, s' ω ≤ s ω

end RobustTechReg


