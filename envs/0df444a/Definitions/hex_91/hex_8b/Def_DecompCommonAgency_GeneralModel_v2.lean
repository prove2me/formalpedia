-- Prove2me | Definitions.hex_91.hex_8b.Def_DecompCommonAgency_GeneralModel_v2
-- name    : DecompCommonAgency_GeneralModel_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:58:13.326377+00:00
-- url     : https://prove2.me/theorems/918b8356-84f4-5a01-9c3a-abf30eda95e7
-- title:
--   PBE with payoff interdependence, tested against deviations with well-defined payoffs
-- statement:
--   **PBE with payoff interdependence, second version** (`IsGeneralPBE_v2`, Section 6). $(M,\sigma)$ is a PBE of the general-payoff model if the agent's strategy $\sigma$ is optimal at every menu profile (`GeneralAgentOptimal`), every principal's equilibrium payoff $\int\!\!\int u_i(o,t)\,\sigma(M,t)(do)\,dF(t)$ is a genuine (integrable) expectation, and no principal $i$ gains from deviating to a nonempty menu $M_i'$ whose payoff $\int\!\!\int u_i(o,t)\,\sigma(M_i',M_{-i},t)(do)\,dF(t)$ is a genuine expectation.
--
--   **Formalization Note.** This replaces `IsGeneralPBE` of `Def_DecompCommonAgency_GeneralModel`; every other object is reused unchanged. The first version required the payoff of every deviation to be integrable. The programs `(P3)` and `(P3')` compare only competitors with integrable payoffs, so they cannot deliver that requirement (for instance when the type space carries a coarse σ-algebra); a deviation whose payoff is not a well-defined expectation is not a profitable deviation.
-- source:
--   arXiv:2604.23971v1, Section 6, pp. 25–27 (PDF 27–29)

import Mathlib
import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

/-!
# Decomposing common agency: PBE with payoff interdependence, second version

All other objects are those of `Def_DecompCommonAgency_GeneralModel`.
-/

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

universe uι uT uO

/-- PBE with payoff interdependence, second version (Section 6).  The agent is optimal at every
menu profile, every principal's equilibrium payoff is a genuine expectation, and no principal
gains from a deviation to a nonempty menu whose payoff is a genuine expectation.  (In the first
version every deviation payoff was required to be integrable, which is not implied by the
decomposition programs: they only compare competitors with integrable payoffs.) -/
def IsGeneralPBE_v2 {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O) : Prop :=
  GeneralAgentOptimal G σ ∧
  ∀ i, GeneralPayoffIntegrable G σ M i ∧
    ∀ Mi' : Menu (O i),
      GeneralPayoffIntegrable G σ (replaceMenu M i Mi') i →
      generalValue G σ (replaceMenu M i Mi') i ≤ generalValue G σ M i

end DecompCommonAgency


