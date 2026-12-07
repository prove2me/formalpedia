-- Prove2me | solution 2 for GlobalTheory.CountConstants.count_constants_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:22:38.948488+00:00
-- url     : https://prove2.me/submissions/d83fb1fa-8ebf-4a34-a5ec-d3951624e222

import Mathlib
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_5f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTypedOfVolumeStep
import Definitions.hex_75.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeStepOfSiegelWeil
import Definitions.hex_34.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountConstantsOfSiegelWeil
import Theorems.hex_58.hex_20.Thm_Formalism_MainNotions_S_CountE_count_class_of_count
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_6c.hex_f9.Thm_GlobalTheory_CountBridge_count_typed_of_volumeStep
import Theorems.hex_6d.hex_27.Thm_GlobalTheory_GaussMean_volumeStep_of_siegelWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.S MeasureTheory
open GlobalTheory GlobalTheory.CountConstants
namespace GlobalTheory.CountConstants
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∃ (c30 : List ℝ → Formalism.MainNotions.S.CountingConstants) (cIc : ℝ),
      (∀ {eps : ℝ} (Fm : FamP eps), 0 ≤ (c30 Fm.cOut).C ∧ 2 * (Fm.CYL + 1) ≤ (c30 Fm.cOut).A) ∧ 0 < cIc ∧
      (∀ {eps : ℝ} (Fm : FamP eps), cIc ≤ (c30 Fm.cOut).c) ∧
      ∀ (P : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop) {eps : ℝ} (Fm : FamP eps),
        CountE.CountAllPointsClass P Fm (c30 Fm.cOut).n0 (c30 Fm.cOut).A (c30 Fm.cOut).C (c30 Fm.cOut).c (c30 Fm.cOut).cb := by
  intro hSW
  have H := GlobalTheory.CountBridge.count_typed_of_volumeStep (GlobalTheory.GaussMean.volumeStep_of_siegelWeil hSW)
  choose n₀ C₀ hC₀ HC using H
  let Af : List ℝ → ℝ := fun l => 2 * (l.getD 6 0 + 1)
  refine ⟨fun l => ⟨0, n₀ (Af l), Af l, 0, C₀ (Af l), 1 / 16, 1 / 16⟩, 1 / 16,
    fun Fm => ⟨hC₀ _, le_refl _⟩, by norm_num, fun Fm => le_refl _, fun P {_} Fm => ⟨by norm_num, by norm_num, ?_⟩⟩
  intro x i
  exact CountE.count_class_of_count P (HC _ _ le_rfl _ le_rfl _)
end GlobalTheory.CountConstants
