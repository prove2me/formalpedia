-- Prove2me | solution 1 for GlobalTheory.HWL.SeriesEval.exists_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:34:38.666533+00:00
-- url     : https://prove2.me/submissions/087d85ec-9460-406a-8a70-c0b19510f33e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueEv
import Theorems.hex_75.hex_c4.Thm_GlobalTheory_HWL_SeriesEval_X_add_C_mem
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c2.hex_a4.Thm_ReciprocityTheory_P1_isAdicComplete_ps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mvEvalAdic_X



set_option autoImplicit false
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.SeriesEval
open PowerSeries IsLocalRing Filter Topology
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
namespace GlobalTheory.HWL.SeriesEval
theorem _root_.solution {c : O} (hc : c ∈ maximalIdeal O) :
    ∃ s : O⟦X⟧ →ₐ[O] O⟦X⟧, s X = X + C c := by
  have : IsAdicComplete (maximalIdeal O⟦X⟧) O⟦X⟧ := ReciprocityTheory.P1.isAdicComplete_ps
  exact ⟨GlobalTheory.mvEvalAdic (σ := Unit) O (maximalIdeal O⟦X⟧) (fun _ => X + C c)
    (fun _ => X_add_C_mem hc), GlobalTheory.mvEvalAdic_X (σ := Unit) _ _ _ ()⟩
end GlobalTheory.HWL.SeriesEval
