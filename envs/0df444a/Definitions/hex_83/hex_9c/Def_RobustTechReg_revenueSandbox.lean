-- Prove2me | Definitions.hex_83.hex_9c.Def_RobustTechReg_revenueSandbox
-- name    : RobustTechReg_revenueSandbox
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:56.442584+00:00
-- url     : https://prove2.me/theorems/839c38b7-3aab-5069-a5a3-8413a2ace3ae
-- title:
--   Revenue motives: the revenue sandbox $\varphi^R$
-- statement:
--   Online Appendix IV.3 (p. 19): the principal's payoff is $V(\mu_\ell,\ell)+\lambda\varphi_\ell$, $\lambda>0$. $\ell_R$ is the (largest) $\mathcal G$-stopping level solving $\sup_\ell E[V(\mu_\ell,\ell)+\lambda U(\mu_\ell,\ell)]$; $R(U,\mathcal G)=E[U(\mu_{\ell_R},\ell_R)-U(\mu_0,0)]$; $\varphi^R_l=R(U,\mathcal G)$ for $l\le\ell_R$ and $+\infty$ otherwise. The principal's payoff is $E[V(\mu_{\ell^*},\ell^*)+\lambda\varphi_{\ell^*}]$ if the agent participates (value of (O) at least $U(\mu_0,0)$) and $0$ otherwise.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix IV.3, p. 19

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- The payoff `w + λ·w'` (as a state-dependent payoff). -/
def StatePayoff.addSMul (w w' : StatePayoff) (lam : ℝ) : StatePayoff :=
  ⟨fun l => w.good l + lam * w'.good l, fun l => w.bad l + lam * w'.bad l⟩

/-- `ℓ_R`: the (largest) `G`-stopping level solving `sup_ℓ E[V(µ_ℓ,ℓ) + λ·U(µ_ℓ,ℓ)]`
(Online Appendix IV.3, p. 19). -/
def IsRevBoundary (S : Setting M L) (u : StatePayoff) (lam : ℝ) (ℓ : Ω → L.Lvl) : Prop :=
  (IsStopLevel S.G ℓ ∧ ∀ ℓ', IsStopLevel S.G ℓ' →
      payVal M S.G (M.v.addSMul u lam) ℓ' ≤ payVal M S.G (M.v.addSMul u lam) ℓ) ∧
    ∀ ℓ', (IsStopLevel S.G ℓ' ∧ ∀ ℓ'', IsStopLevel S.G ℓ'' →
      payVal M S.G (M.v.addSMul u lam) ℓ'' ≤ payVal M S.G (M.v.addSMul u lam) ℓ') →
      ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

/-- The **revenue sandbox** `φ^R` (Online Appendix IV.3, p. 19): `φ^R_l = R(U,G)` if `l ≤ ℓ_R` and
`+∞` otherwise, with `R(U,G) := E[U(µ_{ℓ_R}, ℓ_R) − U(µ₀, 0)]`. -/
noncomputable def revenueSandbox (S : Setting M L) (u : StatePayoff) (ℓR : Ω → L.Lvl) :
    L.Lvl → Ω → EReal :=
  fun s ω => if s ≤ ℓR ω then ((payVal M S.G u ℓR - u.ind M.prior 0 : ℝ) : EReal) else ⊤

open Classical in
/-- The principal's payoff with revenue motives (Online Appendix IV.3, p. 19):
`E[V(µ_{ℓ*}, ℓ*) + λ·φ_{ℓ*}]` at `ℓ* = ℓ*(φ, F, U)` if the agent participates, `0` otherwise. -/
noncomputable def revOutcome (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (lam : ℝ) : EReal :=
  if Participates S F u φ ∧ ∃ ℓ, IsLStar S F u φ ℓ then
    ((payVal M F.F M.v (lstar S F u φ) : ℝ) : EReal) +
      ((lam : ℝ) : EReal) * eExp M.P (fun ω => φ (lstar S F u φ ω) ω)
  else 0

/-- `φ` solves `sup_{φ ∈ Φ} inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U)) + λ·φ_{ℓ*}]`. -/
def SolvesRevL (S : Setting M L) (u : StatePayoff) (lam : ℝ) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' →
    (⨅ F : Learning S, revOutcome S F u φ' lam) ≤ ⨅ F : Learning S, revOutcome S F u φ lam

end RobustTechReg


