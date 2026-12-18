-- Prove2me | Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
-- name    : RobustTechReg_outcome
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:14.873553+00:00
-- url     : https://prove2.me/theorems/ca186727-b646-5511-b58d-c88f11ce75b0
-- title:
--   Adaptive mechanisms $\Phi$, the agent's problem (O), robustness (L)/(D), $\bar\ell$, sandboxes, limit with option, dominance, regularity, equivalence
-- statement:
--   **Adaptive mechanisms** (§2.4): $\Phi$ is the set of extended-real processes $(\varphi_l)_{l\in\mathcal L}$ that are $\mathcal G$-adapted, pathwise lower semicontinuous, and of class (D) on $\{|\varphi_l|<\infty\}$ ($\{\varphi_\ell 1\{|\varphi_\ell|<\infty\}\}$ uniformly integrable over $\mathcal G$-stopping levels $\ell$). **Agent's problem (O)** (§2.5): $\sup_\ell E[U(\mu_\ell,\ell)-\varphi_\ell]$ over $\mathcal F$-stopping levels; $\ell^*(\varphi,\mathcal F,U)$ is its largest solution, and the principal's payoff is $E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]$. Participation: the agent participates when (O) is worth at least $U(\mu_{0-},0)$. $\varphi$ is **learning-robust** for $U$ if $\varphi\in\Phi$ attains $\sup_{\varphi}\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*)]$ (L), and **dually-robust** if it attains $\sup_\varphi\inf_{\mathcal F,U\in\mathcal U}E[V(\mu_{\ell^*},\ell^*)]$ (D) (§2.6). $\bar\ell$ is the largest solution of the **direct experimentation** problem $\sup_\ell E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels; the standing assumption of §3 is that the solution is a.s. unique. The **adaptive sandbox** induced by $\ell$ (Definition 1) is $\varphi_s=0$ for $s\le\ell$ and $+\infty$ for $s>\ell$; $\varphi^*$ is the sandbox induced by $\bar\ell$. A **limit with option** mechanism induced by $\ell$ (§3.2): $\varphi_s=+\infty$ a.s. on $\{s>\ell\}$ and $\varphi_s\ge\varphi_\ell$ a.s. for all $\mathcal G$-stopping levels $s\le\ell$. $\varphi$ **dominates** $\varphi'$ if $E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]\ge E[V(\mu_{\ell^*},\ell^*(\varphi',\mathcal F,U))]$ for all $(\mathcal F,U)$, strictly for some; **undominated** = dominated by no $\varphi'\in\Phi$. **Regular** (Definition 2): a.s. single-peaked or single-dipped paths. **Equivalent** mechanisms: $\varphi=\varphi'+\alpha$ a.s. at every $\mathcal G$-stopping level, with $\alpha$ real and known at the lowest level.
--
--   **Definition 6** (Online Appendix VI.1): a process is right-USCE (respectively left-USCE) when, for every decreasing (respectively increasing) sequence of stopping levels converging to a stopping level, the limsup of expected values is at most the expected value at the limit; USCE means both.
--
--   **Formalization Note** If (O) had no largest solution (Online Appendix VI.1 asserts it always does for $\varphi\in\Phi$) the payoff is taken as $0$. The payoff is evaluated at $\ell^*$, as in the displays (L), (D); participation is used only in Proposition 6. The exceptional floor quota is $0$ off $\bar\ell$ and $-\infty$ at $\bar\ell$; its equivalence class is retained in the corrected full-domain characterizations. USCE is stated for extended-real processes using the mission's non-ambiguous extended expectation.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, §§2.4–3.2, pp. 12–22; Online Appendix VI.1, p. 24

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- The set `Φ` of **adaptive mechanisms** (§2.4, p. 12): extended-real processes `(φ_l)_{l ∈ L}`
that are (i) `G`-adapted, (ii) pathwise lower semicontinuous, and (iii) of class (D) on
`{|φ_l| < +∞}`: the family `{φ_ℓ·1{|φ_ℓ| < ∞} : ℓ a G-stopping level}` is uniformly integrable
(footnote 22). `φ_l` is the tax charged if the agent stops at level `l`; `+∞` prohibits a level
and `−∞` is an unbounded subsidy. -/
def InPhi (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  (∀ l, Measurable[S.G l] (φ l)) ∧ (∀ ω, LowerSemicontinuous (fun l => φ l ω)) ∧
    UniformIntegrable (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (φ (ℓ.1 ω) ω).toReal)
      1 M.P

/-- The agent's objective in **(O)** (§2.5, p. 13): `E[U(µ_ℓ, ℓ) − φ_ℓ]` for an `F`-stopping level
`ℓ`, in the extended reals. -/
noncomputable def agentObj (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) (ℓ : Ω → L.Lvl) : EReal :=
  eExp M.P (fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal) - φ (ℓ ω) ω)

/-- `ℓ` solves (O): an `F`-stopping level maximizing `E[U(µ_ℓ,ℓ) − φ_ℓ]` over all `F`-stopping
levels (the set `O(φ, F, U)` of Online Appendix VI.1). -/
def IsOpt (S : Setting M L) (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    (ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F.F ℓ ∧ ∀ ℓ', IsStopLevel F.F ℓ' → agentObj S F u φ ℓ' ≤ agentObj S F u φ ℓ

/-- `ℓ = ℓ*(φ, F, U)`: the **largest** stopping level solving (O) (§2.5, p. 13): it solves (O)
and every other solution is a.s. below it. -/
def IsLStar (S : Setting M L) (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal)
    (ℓ : Ω → L.Lvl) : Prop :=
  IsOpt S F u φ ℓ ∧ ∀ ℓ', IsOpt S F u φ ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

/-- The value of (O), `sup_ℓ E[U(µ_ℓ,ℓ) − φ_ℓ]` over `F`-stopping levels. -/
noncomputable def agentValue (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) : EReal :=
  ⨆ ℓ : Ω → L.Lvl, ⨆ (_ : IsStopLevel F.F ℓ), agentObj S F u φ ℓ

/-- **Participation** (§2.5, p. 13): the agent participates when (O) is worth at least the payoff of
not developing the technology, `U(µ_{0−}, 0)` (which is `u(θ,0) = g(0)` for every `θ`; it is `0`
under the normalization `u(θ,0) = 0`). Ties are resolved in favour of participating. -/
def Participates (S : Setting M L) (F : Learning S) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) :
    Prop :=
  ((u.ind M.prior 0 : ℝ) : EReal) ≤ agentValue S F u φ

open Classical in
/-- The selected stopping level `ℓ*(φ, F, U)` (a choice of the a.s.-unique largest solution of
(O); if (O) has no largest solution, the agent stops at the lowest level). -/
noncomputable def lstar (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) : Ω → L.Lvl :=
  if h : ∃ ℓ, IsLStar S F u φ ℓ then h.choose else fun _ => L.bot

open Classical in
/-- The principal's payoff **`E[V(µ_{ℓ*}, ℓ*(φ, F, U))]`** under mechanism `φ`, learning `F` and
preference `U` (§2.6, p. 14): the expected principal payoff at the largest optimal stopping level of
(O).

**Formalization Note** As in the displayed problems (L), (D) and the dominance criterion, the payoff
is evaluated at `ℓ*(φ, F, U)`; the participation stage of §2.5 enters only Proposition 6 (revenue
motives, `revOutcome`). Online Appendix VI.1 asserts that (O) always has a largest solution for
`φ ∈ Φ`; should it have none, the payoff is taken to be `0` (no development). -/
noncomputable def outcome (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (φ : L.Lvl → Ω → EReal) : ℝ :=
  if ∃ ℓ, IsLStar S F u φ ℓ then payVal M F.F M.v (lstar S F u φ) else 0

/-- `ℓ` solves `sup_{ℓ ∈ [ℓ₁, ℓ₂]} E[W(µ_ℓ, ℓ)]` over `F`-stopping levels between `ℓ₁` and `ℓ₂`
(Lemma 1, p. 17). -/
def IsOptOn (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (w : StatePayoff)
    (ℓ₁ ℓ₂ ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F ℓ ∧ (∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ ω ∧ ℓ ω ≤ ℓ₂ ω) ∧
    ∀ ℓ', IsStopLevel F ℓ' → (∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ' ω ∧ ℓ' ω ≤ ℓ₂ ω) → payVal M F w ℓ' ≤ payVal M F w ℓ

/-- `ℓ` is the largest solution of `sup_ℓ E[W(µ_ℓ, ℓ)]` over all `F`-stopping levels (an agent with
indirect utility `W` facing no mechanism). -/
def IsLargestMax (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (w : StatePayoff)
    (ℓ : Ω → L.Lvl) : Prop :=
  (IsStopLevel F ℓ ∧ ∀ ℓ', IsStopLevel F ℓ' → payVal M F w ℓ' ≤ payVal M F w ℓ) ∧
    ∀ ℓ', (IsStopLevel F ℓ' ∧ ∀ ℓ'', IsStopLevel F ℓ'' → payVal M F w ℓ'' ≤ payVal M F w ℓ') →
      ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

/-- The learning-robust payoff guarantee `inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U))]` (§2.6, p. 14). -/
noncomputable def worstL (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) : EReal :=
  ⨅ F : Learning S, ((outcome S F u φ : ℝ) : EReal)

/-- The dual-robust payoff guarantee `inf_{F ∈ 𝓕, U ∈ 𝓤} E[V(µ_{ℓ*}, ℓ*(φ,F,U))]` (§2.6, p. 14). -/
noncomputable def worstD (S : Setting M L) (φ : L.Lvl → Ω → EReal) : EReal :=
  ⨅ F : Learning S, ⨅ u ∈ AgentPrefs M.v, ((outcome S F u φ : ℝ) : EReal)

/-- `φ` is **learning-robust** for the known preference `U`: `φ ∈ Φ` attains (L) (§2.6, p. 14). -/
def SolvesL (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' → worstL S u φ' ≤ worstL S u φ

/-- `φ` is **dually-robust**: `φ ∈ Φ` attains (D) (§2.6, p. 14); `Φ*` in Appendix A.4. -/
def SolvesD (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ ∀ φ', InPhi S φ' → worstD S φ' ≤ worstD S φ

/-- `ℓ` solves the principal's **direct experimentation** problem `sup_ℓ E[V(µ_ℓ, ℓ)]` over
`G`-stopping levels (§3, p. 16). -/
def IsPrincipalOpt (S : Setting M L) (ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel S.G ℓ ∧ ∀ ℓ', IsStopLevel S.G ℓ' → payVal M S.G M.v ℓ' ≤ payVal M S.G M.v ℓ

/-- `ℓ = ℓ̄`, the (largest) solution of the direct experimentation problem (§3, p. 16; Appendix A.4,
"`ℓ̄` was defined as the latest optimal stopping level"). -/
def IsLBar (S : Setting M L) (ℓ : Ω → L.Lvl) : Prop :=
  IsPrincipalOpt S ℓ ∧ ∀ ℓ', IsPrincipalOpt S ℓ' → ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓ ω

/-- The standing assumption of §3 (p. 16, "we will assume `ℓ̄` is the unique solution"): the direct
experimentation problem has an a.s. unique solution. -/
def UniquePrincipalOpt (S : Setting M L) : Prop :=
  ∀ ℓ ℓ', IsPrincipalOpt S ℓ → IsPrincipalOpt S ℓ' → ℓ =ᵐ[M.P] ℓ'

/-- **Definition 1** (§3, p. 16): the **adaptive sandbox** induced by the stopping level `ℓ`,
`φ_s = 0` if `s ≤ ℓ` and `φ_s = +∞` if `s > ℓ`. `φ* = sandbox ℓ̄`. -/
noncomputable def sandbox (ℓ : Ω → L.Lvl) : L.Lvl → Ω → EReal :=
  fun s ω => if s ≤ ℓ ω then 0 else ⊤

open Classical in
/-- The exceptional floor-quota mechanism isolated in Appendix A.4 (p. 55): it charges zero away
from the direct-experimentation boundary and an infinite subsidy exactly at that boundary. -/
noncomputable def floorQuota (ℓ : Ω → L.Lvl) : L.Lvl → Ω → EReal :=
  fun s ω => if s = ℓ ω then ⊥ else 0

/-- No infinite subsidies: `φ_s > −∞` a.s. for every `G`-stopping level `s` (the class of
mechanisms the proofs of Appendix A.4 focus on after Lemma 3, p. 55). -/
def NoInfSubsidy (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ s, IsStopLevel S.G s → ∀ᵐ ω ∂M.P, φ (s ω) ω ≠ ⊥

/-- **Limit with option mechanism** induced by the `G`-stopping level `ℓ` (§3.2, p. 22):
(i) Limit: `φ_s = +∞` a.s. on `{s > ℓ}` for every `G`-stopping level `s`;
(ii) Option: `φ_s ≥ φ_ℓ` a.s. for all `G`-stopping levels `s ≤ ℓ`. -/
def IsLimitWithOption (S : Setting M L) (φ : L.Lvl → Ω → EReal) (ℓ : Ω → L.Lvl) : Prop :=
  (∀ s, IsStopLevel S.G s → ∀ᵐ ω ∂M.P, ℓ ω < s ω → φ (s ω) ω = ⊤) ∧
    (∀ s, IsStopLevel S.G s → (∀ᵐ ω ∂M.P, s ω ≤ ℓ ω) → ∀ᵐ ω ∂M.P, φ (ℓ ω) ω ≤ φ (s ω) ω)

/-- **Definition 6** (Online Appendix VI.1, p. OA-25): a process is right upper
semicontinuous in expectation along stopping levels when expectations at every decreasing sequence
of stopping levels have limsup at most the expectation at the limiting stopping level. -/
def RightUSCE (P : Measure Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (Z : L.Lvl → Ω → EReal) : Prop :=
  ∀ (ℓ : Ω → L.Lvl) (ℓn : ℕ → Ω → L.Lvl), IsStopLevel F ℓ →
    (∀ n, IsStopLevel F (ℓn n)) → (∀ ω, Antitone (fun n => ℓn n ω)) →
    (∀ ω, Tendsto (fun n => ℓn n ω) atTop (𝓝 (ℓ ω))) →
    limsup (fun n => eExp P (fun ω => Z (ℓn n ω) ω)) atTop ≤
      eExp P (fun ω => Z (ℓ ω) ω)

/-- **Definition 6** (Online Appendix VI.1, p. OA-25): left upper semicontinuity in
expectation along increasing stopping levels. -/
def LeftUSCE (P : Measure Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (Z : L.Lvl → Ω → EReal) : Prop :=
  ∀ (ℓ : Ω → L.Lvl) (ℓn : ℕ → Ω → L.Lvl), IsStopLevel F ℓ →
    (∀ n, IsStopLevel F (ℓn n)) → (∀ ω, Monotone (fun n => ℓn n ω)) →
    (∀ ω, Tendsto (fun n => ℓn n ω) atTop (𝓝 (ℓ ω))) →
    limsup (fun n => eExp P (fun ω => Z (ℓn n ω) ω)) atTop ≤
      eExp P (fun ω => Z (ℓ ω) ω)

/-- **Definition 6**: upper semicontinuity in expectation along stopping levels in both
directions. -/
def USCE (P : Measure Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (Z : L.Lvl → Ω → EReal) : Prop :=
  RightUSCE P F Z ∧ LeftUSCE P F Z

/-- **Dominance** (§2.6, p. 15): `φ` dominates `φ'` if for every learning process and every agent
preference `E[V(µ_{ℓ*}, ℓ*(φ,F,U))] ≥ E[V(µ_{ℓ*}, ℓ*(φ',F,U))]`, strictly for some `(F, U)`. -/
def Dominates (S : Setting M L) (φ φ' : L.Lvl → Ω → EReal) : Prop :=
  (∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, outcome S F u φ' ≤ outcome S F u φ) ∧
    ∃ F : Learning S, ∃ u ∈ AgentPrefs M.v, outcome S F u φ' < outcome S F u φ

/-- `φ` is **undominated**: no adaptive mechanism dominates it (§2.6, p. 15). -/
def Undominated (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ¬ ∃ φ', InPhi S φ' ∧ Dominates S φ' φ

/-- A path is **single-peaked**: nondecreasing up to some level and nonincreasing after it. -/
def SinglePeaked {α : Type*} [LinearOrder α] (f : α → EReal) : Prop :=
  ∃ m, MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Ici m)

/-- A path is **single-dipped**: nonincreasing up to some level and nondecreasing after it. -/
def SingleDipped {α : Type*} [LinearOrder α] (f : α → EReal) : Prop :=
  ∃ m, AntitoneOn f (Set.Iic m) ∧ MonotoneOn f (Set.Ici m)

/-- **Definition 2** (Regularity, §3.2, p. 20): `φ` is almost surely single-peaked or
single-dipped. -/
def IsRegular (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ᵐ ω ∂M.P, SinglePeaked (fun l => φ l ω) ∨ SingleDipped (fun l => φ l ω)

/-- **Equivalent mechanisms** (§2.4, p. 12): `φ = φ' + α` for a random variable `α` known before
any technology is developed. Here `α` is measurable with respect to the principal's information at
the lowest level, and the identity holds a.s. at every `G`-stopping level (the form in which the
proof of Theorem 2, p. 68, concludes equivalence). -/
def EquivMech (S : Setting M L) (φ φ' : L.Lvl → Ω → EReal) : Prop :=
  ∃ α : Ω → ℝ, Measurable[S.G L.bot] α ∧
    ∀ s, IsStopLevel S.G s → ∀ᵐ ω ∂M.P, φ (s ω) ω = φ' (s ω) ω + ((α ω : ℝ) : EReal)

/-- A mechanism is in the exceptional floor-quota equivalence class described immediately after
Lemma 3 (Appendix A.4, p. 55). -/
def IsFloorQuota (S : Setting M L) (φ : L.Lvl → Ω → EReal) (ℓ : Ω → L.Lvl) : Prop :=
  EquivMech S φ (floorQuota ℓ)

end RobustTechReg


