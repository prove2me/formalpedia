-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ClaimVanishDimZero_proof_e9e5d1176176
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:52.699074+00:00
-- url     : https://prove2.me/submissions/4c58d38a-d606-4507-980f-7c5626e0624d

import Mathlib
import Definitions.hex_61.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsStepDataDimZero
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
import Definitions.hex_f0.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ClaimVanishDimZero
theorem _root_.solution (h₁ : PointChartField.Statement) (h₂ : CechPointVanish.Statement) :
    ClaimVanishDimZero.Statement := by
  intro F _ K _ _ ι _ _ Ω _ _ y k₀ μ r a m c₁ σ hd
  exact ⟨0, fun b c _ => h₂ F K ι Ω y (h₁ F K ι Ω y hd.2.1) _⟩
end ClaimVanishDimZero
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
