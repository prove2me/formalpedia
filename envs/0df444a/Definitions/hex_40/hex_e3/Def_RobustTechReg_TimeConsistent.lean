-- Prove2me | Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
-- name    : RobustTechReg_TimeConsistent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:56.327485+00:00
-- url     : https://prove2.me/theorems/40e34830-8223-5508-8d24-0ed65b21e7dd
-- title:
--   Time-consistency (stopping and continuing histories)
-- statement:
--   **Time-consistency** (§3.3, pp. 24–25). For a $\mathcal G$-stopping level $h$ and a mechanism $\varphi'$, let $\ell'$ be the agent's largest solution of $\sup_{s\ge h}E[U_{\varphi'}(\mu_s,s)]$ over $\mathcal F$-stopping levels $s\ge h$. $\varphi'$ **conditionally dominates** $\varphi$ on an event $E(\mathcal F,U)$ at $h$ if for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$ and every $A\in\mathcal G_h$, $E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))1_{A\cap E}]\le E[V(\mu_{\ell'},\ell')1_{A\cap E}]$ (i.e. $E[\cdot\mid\mathcal G_h,E]$ ordered a.s.), with strict inequality for some $(\mathcal F,U)$ and $A$. $\varphi$ is **time-consistent** if for every $\mathcal G$-stopping level $h$: (i) no $\varphi'\in\Phi$ conditionally dominates $\varphi$ on the stopping event $\{\ell^*=h\}$, and (ii) no $\varphi'\in\Phi$ conditionally dominates $\varphi$ on the continuation event $\{\ell^*>h\}$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, §3.3, pp. 24–25

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- The principal's realized payoff `V(µ_ℓ, ℓ)` at the stopping level `ℓ` under learning `F`. -/
noncomputable def princRV (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => M.v.ind (belief M F ℓ ω) (ℓ ω)

/-- `ℓ` solves the continuation problem `sup_{s ≥ h} E[U_φ(µ_s, s)]` over `F`-stopping levels
`s ≥ h` (§3.3, p. 24). -/
def IsContOpt (S : Setting M L) (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    (h ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F.F ℓ ∧ (∀ᵐ ω ∂M.P, h ω ≤ ℓ ω) ∧
    ∀ ℓ', IsStopLevel F.F ℓ' → (∀ᵐ ω ∂M.P, h ω ≤ ℓ' ω) → agentObj S F u φ ℓ' ≤ agentObj S F u φ ℓ

/-- `ℓ` is the largest solution of the continuation problem from `h`. -/
def IsContLStar (S : Setting M L) (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    (h ℓ : Ω → L.Lvl) : Prop :=
  IsContOpt S F u φ h ℓ ∧ ∀ ℓ', IsContOpt S F u φ h ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

open Classical in
/-- `ℓ'`: the largest solution of `sup_{s ≥ h} E[U_{φ'}(µ_s, s)]` (§3.3, p. 24); if it has none,
the agent stops at `h`. -/
noncomputable def contLStar (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) : Ω → L.Lvl :=
  if hh : ∃ ℓ, IsContLStar S F u φ h ℓ then hh.choose else h

/-- Weak conditional dominance of `φ` by `φ'` on the event `E(F,U)` at the `G`-stopping level `h`:
for every `(F, U) ∈ 𝓕 × 𝓤`, `E[V(µ_{ℓ*}, ℓ*(φ,F,U)) | G_h, E] ≤ E[V(µ_{ℓ'}, ℓ') | G_h, E]`, i.e.
`E[V(ℓ*)·1_{A ∩ E}] ≤ E[V(ℓ')·1_{A ∩ E}]` for every `A ∈ G_h`, where `ℓ'` is the agent's largest
continuation solution from `h` facing `φ'`. -/
def CondWeakDom (S : Setting M L) (φ φ' : L.Lvl → Ω → EReal) (h : Ω → L.Lvl)
    (E : Learning S → StatePayoff → Set Ω) : Prop :=
  ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∀ A : Set Ω, MeasurableSet[stopSigma S.G h] A →
    ∫ ω in A ∩ E F u, princRV M F.F (lstar S F u φ) ω ∂M.P ≤
      ∫ ω in A ∩ E F u, princRV M F.F (contLStar S F u φ' h) ω ∂M.P

/-- Conditional dominance: weak conditional dominance with strict inequality for some `(F, U)`
(on some `A ∈ G_h`). -/
def CondDom (S : Setting M L) (φ φ' : L.Lvl → Ω → EReal) (h : Ω → L.Lvl)
    (E : Learning S → StatePayoff → Set Ω) : Prop :=
  CondWeakDom S φ φ' h E ∧
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v, ∃ A : Set Ω, MeasurableSet[stopSigma S.G h] A ∧
      ∫ ω in A ∩ E F u, princRV M F.F (lstar S F u φ) ω ∂M.P <
        ∫ ω in A ∩ E F u, princRV M F.F (contLStar S F u φ' h) ω ∂M.P

/-- The stopping event `{ℓ*(φ,F,U) = h}`. -/
def stopEvent (S : Setting M L) (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    Learning S → StatePayoff → Set Ω :=
  fun F u => {ω | lstar S F u φ ω = h ω}

/-- The continuation event `{ℓ*(φ,F,U) > h}`. -/
def contEvent (S : Setting M L) (φ : L.Lvl → Ω → EReal) (h : Ω → L.Lvl) :
    Learning S → StatePayoff → Set Ω :=
  fun F u => {ω | h ω < lstar S F u φ ω}

/-- **Time-consistency** (§3.3, pp. 24–25): for each `G`-stopping level `ℓ`,
(i) *Stopping*: there is no `φ' ∈ Φ` that conditionally dominates `φ` on `{ℓ* = ℓ}`;
(ii) *Continuing*: there is no `φ' ∈ Φ` that conditionally dominates `φ` on `{ℓ* > ℓ}`. -/
def TimeConsistent (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ h, IsStopLevel S.G h →
    (¬ ∃ φ', InPhi S φ' ∧ CondDom S φ φ' h (stopEvent S φ h)) ∧
      (¬ ∃ φ', InPhi S φ' ∧ CondDom S φ φ' h (contEvent S φ h))

end RobustTechReg


