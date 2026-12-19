-- Prove2me | Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
-- name    : RobustTechReg_outcome_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:53.883493+00:00
-- url     : https://prove2.me/theorems/3538f8a7-46a4-51ec-82db-0171daaac4c0
-- title:
--   Adaptive mechanisms $\Phi$ with a well-posed agent problem; robustness (L)/(D) and undominatedness over this class
-- statement:
--   **Well-posedness** (`WellPosed`). A mechanism $\varphi$ makes the agent's problem (O) well posed if for every agent learning process $\mathcal F\in\mathfrak F$ and every preference $U\in\mathcal U$ the problem $\sup_\ell E[U(\mu_\ell,\ell)-\varphi_\ell]$ over $\mathcal F$-stopping levels has a largest solution $\ell^*(\varphi,\mathcal F,U)$ (the property asserted in footnote 26 and Online Appendix VI.1).
--
--   **Adaptive mechanisms, second version** (`InPhi_v2`). $\Phi$ is the set of extended-real processes $(\varphi_l)_{l\in\mathcal L}$ that (a) satisfy (i)–(iii) of §2.4 ($\mathcal G$-adapted, pathwise lower semicontinuous, class (D) on $\{|\varphi_l|<\infty\}$), (b) are progressively measurable with respect to $\mathcal G$, and (c) make (O) well posed.
--
--   **Robustness and dominance over this class.** $\varphi$ is **learning-robust** for $U$ (`SolvesL_v2`) if $\varphi\in\Phi$ and $\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi',\mathcal F,U))]\le\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]$ for every $\varphi'\in\Phi$; **dually-robust** (`SolvesD_v2`) is the same with the infimum over $(\mathcal F,U)\in\mathfrak F\times\mathcal U$; $\varphi$ is **undominated** (`Undominated_v2`) if no $\varphi'\in\Phi$ dominates it.
--
--   **Formalization Note.** These replace `InPhi`, `SolvesL`, `SolvesD`, `Undominated` of `Def_RobustTechReg_outcome`; every other object (the agent's objective, $\ell^*$, the payoff `outcome`, the guarantees `worstL`, `worstD`, dominance, sandboxes) is reused unchanged. In the first version $\Phi$ contained mechanisms for which (O) has no largest solution — for instance an infinite subsidy $\varphi_l=-\infty$ at a level that is not the last non-prohibited one, where every stopping level reaching $l$ with positive probability is optimal — and the principal's payoff was then set to $0$ by convention, which made such mechanisms spuriously attractive (or unattractive) in (L), (D) and in the dominance order. For $\varphi$ in the present class the convention is never used. Infinite subsidies are not excluded as such: a floor at the last non-prohibited level is still in $\Phi$. Progressive measurability (automatic for a finite $\mathcal L$) makes $\varphi_\ell$ a random variable at every stopping level.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, §§2.4–2.6, pp. 12–15 (footnote 26); Online Appendix VI.1

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- **Well-posedness of the agent's problem (O)** under the mechanism `φ` (§2.5, footnote 26;
Online Appendix VI.1): for every agent learning process `F ∈ 𝓕` and every preference `U ∈ 𝓤`, the
stopping problem (O) has a largest solution `ℓ*(φ, F, U)`.

The paper asserts this for every `φ ∈ Φ`. It can fail for mechanisms taking the value `−∞` (an
infinite subsidy at a level that is not the last non-prohibited one makes every stopping level
that reaches it with positive probability optimal, and such levels have no largest element), so
it is recorded here as a property of the mechanism. -/
def WellPosed (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∃ ℓ, IsLStar S F u φ ℓ

/-- The set `Φ` of **adaptive mechanisms**, second version (§2.4, p. 12): an extended-real process
`(φ_l)_{l ∈ L}` that

* satisfies (i)–(iii) of §2.4 (`InPhi`: `G`-adapted, pathwise lower semicontinuous, class (D) on
  `{|φ_l| < ∞}`);
* is progressively measurable with respect to `G` (so that `φ_ℓ` is a random variable for every
  stopping level `ℓ`; automatic when `L` is finite);
* makes the agent's problem (O) well posed (`WellPosed`): `ℓ*(φ, F, U)` exists for all
  `(F, U) ∈ 𝓕 × 𝓤`.

For such `φ` the fallback value in `outcome` and `lstar` is never used. -/
def InPhi_v2 (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi S φ ∧ IsStronglyProgressive S.G φ ∧ WellPosed S φ

/-- `φ` is **learning-robust** for the known preference `U` (second version): `φ ∈ Φ` (`InPhi_v2`)
attains (L) among the mechanisms in `Φ` (§2.6, p. 14). -/
def SolvesL_v2 (S : Setting M L) (u : StatePayoff) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi_v2 S φ ∧ ∀ φ', InPhi_v2 S φ' → worstL S u φ' ≤ worstL S u φ

/-- `φ` is **dually-robust** (second version): `φ ∈ Φ` (`InPhi_v2`) attains (D) among the
mechanisms in `Φ` (§2.6, p. 14). -/
def SolvesD_v2 (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  InPhi_v2 S φ ∧ ∀ φ', InPhi_v2 S φ' → worstD S φ' ≤ worstD S φ

/-- `φ` is **undominated** (second version): no adaptive mechanism in `Φ` (`InPhi_v2`) dominates
it (§2.6, p. 15). -/
def Undominated_v2 (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ¬ ∃ φ', InPhi_v2 S φ' ∧ Dominates S φ' φ

end RobustTechReg


