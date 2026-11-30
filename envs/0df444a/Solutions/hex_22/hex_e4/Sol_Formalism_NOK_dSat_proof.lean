-- Prove2me | solution 1 for Formalism.NOK.dSat_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:11:16.649182+00:00
-- url     : https://prove2.me/submissions/492b303f-f2e9-4a1d-91c3-c95db7d27a07

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_93.hex_8f.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FrobIterQModPrimeHolds
import Definitions.hex_ac.hex_70.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FiniteCocyclesLeCocycles
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
import Definitions.hex_c5.hex_12.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open PowerSeries
namespace Formalism.NOK
theorem _root_.solution : DSat := by
  intro O _ _ ϖ hϖ p v N hN hv h c hc
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  rw [Ideal.mem_span_pair] at hc
  obtain ⟨a, b, hab⟩ := hc
  have hp0 : PowerSeries.constantCoeff p = ϖ * PowerSeries.constantCoeff q := by
    have h1 := congrArg PowerSeries.constantCoeff hq
    simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : N ≠ 0), mul_zero, sub_zero] at h1
    exact h1
  have hc0 := congrArg PowerSeries.constantCoeff hab
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, hp0] at hc0
  exact ⟨PowerSeries.constantCoeff a + PowerSeries.constantCoeff b * PowerSeries.constantCoeff q, by
    rw [← hc0]
    ring⟩
end Formalism.NOK
