-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_subfield_valuation_closure__ffbbe5f6a25a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:03.688127+00:00
-- url     : https://prove2.me/submissions/92c270c5-437a-4799-94f9-909df0167f10

import Mathlib
import Definitions.hex_5f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosure
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Theorems.hex_1b.hex_59.Thm_GlobalTheory_exists_subfield_valuation_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (U : Type) [Field U] (v : Valuation U (WithZero (Multiplicative ℤ))) (S : Subfield U), ∃ S' : Subfield U, ∀ u, u ∈ S' ↔ ∀ γ : WithZero (Multiplicative ℤ), γ ≠ 0 → ∃ s ∈ S, v (u - s) < γ := by
  first | exact @GlobalTheory.exists_subfield_valuation_closure | exact GlobalTheory.exists_subfield_valuation_closure | (intros; apply GlobalTheory.exists_subfield_valuation_closure <;> assumption)
end _root_.GlobalTheory.T
