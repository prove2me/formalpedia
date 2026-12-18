-- Prove2me | Definitions.hex_f9.hex_c4.Def_RobustTechReg_endoWorst
-- name    : RobustTechReg_endoWorst
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:14.605251+00:00
-- url     : https://prove2.me/theorems/f9c45460-0d09-55a4-a9c1-f445bb3b0a61
-- title:
--   Endogenous agent information: flow information, information costs, the ambiguity set and the robust payoffs
-- statement:
--   Online Appendix IV.2 (p. 17; sign corrected). $\mathcal E$ is the set of pairs $(C,H)$ with $H:[0,1]\to\mathbb R$ concave and continuous and $C:\mathbb R\to\mathbb R$ weakly increasing with $C(0)=0$. For an agent learning process $\mathcal F$, a **flow-information plan** consists of a right-continuous version $\mu_l$ of $E[\theta|\mathcal F_l]$, versions $\nu_{l,l'}$ of $E[\theta|\mathcal F_l\vee\mathcal G_{l'}]$ right-continuous in $l'$, the a.s. limit $Z_l=\lim_{l'\downarrow l}\frac{H(\nu_{l,l'})-H(\mu_{l'})}{l'-l}$ (required to exist and be integrable), and a jointly measurable nonnegative version of the **flow information** $I_l=E[Z_l|\mathcal F_l]$. The information cost up to $\ell$ is the printed $\int_{\min\mathcal L}^{\ell}C(I_s)\,ds$. The agent solves $\sup_{\mathcal F,\ell}E[U(\mu_\ell,\ell)-\varphi_\ell-\int_0^\ell C(I_s)ds]$ over learning processes admitting a plan and $\mathcal F$-stopping levels; $\ell^*(\varphi,(H,C),U)$ is the largest solution, and the principal's payoff $E[V(\mu_{\ell^*},\ell^*)]$ is taken at the worst learning process among those attaining that largest solution ($0$ if no largest solution exists). `endoWorst` is $\inf_{(C,H)\in\mathcal E}$ of this payoff and `endoWorstD` is $\inf_{(C,H)\in\mathcal E,\,U\in\mathcal U}$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix IV.2, p. 17

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- The ambiguity set `𝓔` of **information technologies** `(C, H)` (Online Appendix IV.2, p. 17):
`H : Δ(Θ) = [0,1] → ℝ` is a concave and continuous measure of uncertainty and `C : ℝ → ℝ` is a
weakly increasing cost function with `C(0) = 0`. -/
def InfoTech (C H : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) H ∧ ContinuousOn H (Set.Icc (0 : ℝ) 1) ∧ Monotone C ∧ C 0 = 0

/-- A **flow-information plan** for the agent learning process `F` and the uncertainty measure `H`
(Online Appendix IV.2, p. 17; sign corrected). It carries
* `μ`: a right-continuous version of the posterior `E[θ | F_l]`;
* `ν l l'` (`l ≤ l'`): a version of the counterfactual belief `E[θ | F_l ∨ G_{l'}]`,
  right-continuous in `l'`;
* `Z l`: the a.s. pathwise limit `lim_{l' ↓ l} (H(E[θ|F_l ∨ G_{l'}]) − H(E[θ|F_{l'}]))/(l' − l)`,
  required to be integrable;
* `I`: a jointly measurable version of the **flow information** `I_l = E[Z_l | F_l]`.

**Formalization Note** The paper prints the numerator as `H(E[θ|F_{l'}]) − H(E[θ|F_l ∨ G_{l'}])`.
Since `E[θ|F_l ∨ G_{l'}] = E[E[θ|F_{l'}] | F_l ∨ G_{l'}]` and `H` is concave, conditional Jensen makes
that difference nonpositive in conditional mean, so the printed flow information is `≤ 0` and
`C(I) ≤ C(0) = 0` would make information acquisition free or subsidized; the proof of Proposition 5
(p. OA-18, "C ≥ 0") needs nonnegative costs. The numerator is therefore the uncertainty reduction
`H(E[θ|F_l ∨ G_{l'}]) − H(E[θ|F_{l'}])`. A learning process admits a plan only when the limit
defining `I_l` exists a.s. and is integrable (the paper presumes `I_l` well defined); the data
`μ, ν, Z, I` are versions, and any two plans for the same `F` give the same expected cost. -/
structure FlowInfoPlan (S : Setting M L) (H : ℝ → ℝ) (F : Learning S) where
  μ : L.Lvl → Ω → ℝ
  μ_version : ∀ l, μ l =ᵐ[M.P] M.P[M.θ | F.F l]
  μ_rc : ∀ ω l, ContinuousWithinAt (fun l' => μ l' ω) (Set.Ici l) l
  ν : L.Lvl → L.Lvl → Ω → ℝ
  ν_version : ∀ l l', l ≤ l' → ν l l' =ᵐ[M.P] M.P[M.θ | F.F l ⊔ S.G l']
  ν_rc : ∀ ω l l', l ≤ l' → ContinuousWithinAt (fun l'' => ν l l'' ω) (Set.Ici l') l'
  Z : L.Lvl → Ω → ℝ
  Z_lim : ∀ l, ∀ᵐ ω ∂M.P, Tendsto
    (fun l' : L.Lvl => (H (ν l l' ω) - H (μ l' ω)) / ((l' : ℝ) - (l : ℝ))) (𝓝[>] l) (𝓝 (Z l ω))
  Z_int : ∀ l, Integrable (Z l) M.P
  I : L.Lvl → Ω → ℝ
  I_version : ∀ l, I l =ᵐ[M.P] M.P[Z l | F.F l]
  I_meas : Measurable (fun q : L.Lvl × Ω => I q.1 q.2)
  I_nonneg : ∀ l, ∀ᵐ ω ∂M.P, 0 ≤ I l ω

open Classical in
/-- The accumulated information cost `∫_{min L}^{ℓ} C(I_s) ds` of a plan up to the level `ℓ(ω)`
(Online Appendix IV.2, p. 17), as an element of `[0, ∞]`. A `FlowInfoPlan` records the
nonnegativity delivered by conditional Jensen, so the integrand is the printed `C(I_s)`. -/
noncomputable def infoCost {S : Setting M L} {H : ℝ → ℝ} {F : Learning S} (C : ℝ → ℝ)
    (pl : FlowInfoPlan S H F) (ℓ : Ω → L.Lvl) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc ((L.bot : L.Lvl) : ℝ) ((ℓ ω : L.Lvl) : ℝ),
    ENNReal.ofReal (C (if h : s ∈ L.carrier then pl.I ⟨s, h⟩ ω else 0))

/-- The agent's objective in the **joint information-acquisition and stopping problem**
(Online Appendix IV.2, p. 17): `E[U(µ_ℓ, ℓ) − φ(ℓ) − ∫_0^ℓ C(I_s) ds]` for an `F`-stopping level `ℓ`. -/
noncomputable def endoObj (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    {H : ℝ → ℝ} (C : ℝ → ℝ) (F : Learning S) (pl : FlowInfoPlan S H F) (ℓ : Ω → L.Lvl) : EReal :=
  eExp M.P (fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω -
    ((infoCost C pl ℓ ω : ℝ≥0∞) : EReal))

/-- `(F, ℓ)` solves the agent's joint problem `sup_{F ∈ 𝓕, ℓ} E[U(µ,ℓ) − φ(ℓ) − ∫_0^ℓ C(I_s)ds]`:
`F` admits a flow-information plan, `ℓ` is an `F`-stopping level, and no other admissible learning
process and stopping level does better. -/
def IsEndoOpt (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) (H C : ℝ → ℝ)
    (F : Learning S) (ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F.F ℓ ∧ ∃ pl : FlowInfoPlan S H F,
    ∀ (F' : Learning S) (pl' : FlowInfoPlan S H F') (ℓ' : Ω → L.Lvl), IsStopLevel F'.F ℓ' →
      endoObj S u φ C F' pl' ℓ' ≤ endoObj S u φ C F pl ℓ

/-- `(F, ℓ)` realizes `ℓ*(φ, (H, C), U)`: a solution of the joint problem whose stopping level is
a.s. at least that of every other solution (the largest-stopping-level selection of §2.5). -/
def IsEndoLStar (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) (H C : ℝ → ℝ)
    (F : Learning S) (ℓ : Ω → L.Lvl) : Prop :=
  IsEndoOpt S u φ H C F ℓ ∧
    ∀ (F' : Learning S) (ℓ' : Ω → L.Lvl), IsEndoOpt S u φ H C F' ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

open Classical in
/-- The principal's payoff `E[V(µ_{ℓ*}, ℓ*(φ, (H, C), U))]` with endogenous agent information:
the expected principal payoff at the largest solution of the joint problem, evaluated at the worst
learning process among those the agent may choose at that solution (`0`, no development, if the
joint problem has no largest solution). -/
noncomputable def endoOutcome (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    (H C : ℝ → ℝ) : EReal :=
  if ∃ F ℓ, IsEndoLStar S u φ H C F ℓ then
    ⨅ (F : Learning S) (ℓ : Ω → L.Lvl) (_ : IsEndoLStar S u φ H C F ℓ),
      ((payVal M F.F M.v ℓ : ℝ) : EReal)
  else 0

/-- `inf_{(C,H) ∈ 𝓔} E[V(µ_{ℓ*}, ℓ*(φ, (H, C), U))]` (Proposition 5, first problem). -/
noncomputable def endoWorst (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) : EReal :=
  ⨅ (C : ℝ → ℝ) (H : ℝ → ℝ) (_ : InfoTech C H), endoOutcome S u φ H C

/-- `inf_{(C,H) ∈ 𝓔, U ∈ 𝓤} E[V(µ_{ℓ*}, ℓ*(φ, (H, C), U))]` (Proposition 5, second problem). -/
noncomputable def endoWorstD (S : Setting M L) (φ : L.Lvl → Ω → EReal) : EReal :=
  ⨅ (C : ℝ → ℝ) (H : ℝ → ℝ) (_ : InfoTech C H) (u : StatePayoff) (_ : u ∈ AgentPrefs M.v),
    endoOutcome S u φ H C

end RobustTechReg


