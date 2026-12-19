-- Prove2me | Definitions.hex_fa.hex_b7.Def_DecompCommonAgency_Model_v2
-- name    : DecompCommonAgency_Model_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:36.431415+00:00
-- url     : https://prove2.me/theorems/fab780f6-80d6-5045-9ed6-3ef4ab71f7d3
-- title:
--   Agent optimality and PBE of the menu game with the max-attainment convention made explicit
-- statement:
--   Second version of Condition 1 and of the pure-menu PBE of Definition 1.
--
--   **Well-posed menu profile** (`MenuWellPosed`). The agent's problem at a menu profile $(M_1,\dots,M_n)$ is well posed if for every type $t$ the maximum of $V(o,t)$ over $o\in\prod_i M_i$ is attained (the paper's standing convention, footnote 3: "whenever I use max, I implicitly assume that it is well-defined").
--
--   **Agent optimality** (`AgentOptimal_v2`). At every on- or off-path menu profile at which the agent's problem is well posed, and for every type, the agent's lottery is a probability measure with nonempty support, and every outcome profile in the support maximizes the agent's utility over the product menu. At other menu profiles the agent's behaviour is unrestricted.
--
--   **PBE** (`IsPBE_v2`). $(M,\sigma)$ is a PBE if the agent's problem at $M$ is well posed, $\sigma$ is agent-optimal in the above sense, every principal's equilibrium payoff $\int\!\!\int u_i(o_i,t)\,\sigma(M,t)(do)\,dF(t)$ is a genuine (integrable) expectation, and no principal $i$ gains from deviating to a nonempty menu $M_i'$ such that the agent's problem at $(M_i',M_{-i})$ is well posed and the deviation payoff is a genuine expectation.
--
--   **Formalization Note.** These replace `AgentOptimal` and `IsPBE` of `Def_DecompCommonAgency_Model`; menus, strategies, payoffs, indirect utility, `(P1)` and `(UPR)` are reused unchanged. The first version required a utility-maximizing lottery at every menu profile, including profiles at which no maximum exists (e.g. an open interval of outcomes with a strictly increasing utility), and required every deviation payoff to be integrable; both requirements can fail for reasons unrelated to the decomposition programs, which compare only competitors with attained maxima and integrable payoffs.
-- source:
--   arXiv:2604.23971v1, Section 2 (Condition 1, Definition 1) and footnote 3, pp. 5–7 (PDF 7–9)

import Mathlib
import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model

/-!
# Decomposing common agency: equilibrium with the max-attainment convention made explicit

Second version of agent optimality (Condition 1) and of pure-menu PBE (Definition 1) of
Feng (2026).  The paper's standing convention (footnote 3) is that every displayed maximum is
well-defined.  Here this is a property of a menu profile (`MenuWellPosed`), and the agent's
behaviour and the principals' deviations are constrained only at menu profiles that have it.
All other objects are those of `Def_DecompCommonAgency_Model`.
-/

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

universe uι uT uO

/-- The agent's problem at the menu profile `M` is well posed: for every type the maximum of the
agent's utility over the product menu is attained (footnote 3). -/
def MenuWellPosed {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (M : MenuProfile ι O) : Prop :=
  ∀ t, ∃ o, InMenuProfile M o ∧ ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t

/-- The paper's Condition 1, second version: at every on- or off-path menu profile at which the
agent's problem is well posed, the agent's lottery is a probability measure with nonempty
support, and every supported outcome maximizes utility over the product menu.  At a menu profile
with no utility-maximizing outcome for some type the agent's behaviour is unrestricted. -/
def AgentOptimal_v2 {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (σ : AgentStrategy ι T O) : Prop :=
  ∀ M, MenuWellPosed m M → ∀ t,
    σ M t Set.univ = 1 ∧
    (σ M t).support.Nonempty ∧
    ∀ o ∈ (σ M t).support,
      InMenuProfile M o ∧ ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t

/-- A pure-menu PBE, second version (Definition 1).  The equilibrium menu profile is well posed,
the agent is optimal (`AgentOptimal_v2`), every principal's equilibrium payoff is a genuine
expectation, and no principal gains from a deviation to a nonempty menu `Mi'` such that the
agent's problem at the deviation profile is well posed and the deviation payoff is a genuine
expectation. -/
def IsPBE_v2 {ι : Type uι} [DecidableEq ι] {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O) : Prop :=
  MenuWellPosed m M ∧ AgentOptimal_v2 m σ ∧
  ∀ i, PayoffIntegrable m σ M i ∧
    ∀ Mi' : Menu (O i),
      MenuWellPosed m (replaceMenu M i Mi') →
      PayoffIntegrable m σ (replaceMenu M i Mi') i →
      principalValue m σ (replaceMenu M i Mi') i ≤ principalValue m σ M i

end DecompCommonAgency


