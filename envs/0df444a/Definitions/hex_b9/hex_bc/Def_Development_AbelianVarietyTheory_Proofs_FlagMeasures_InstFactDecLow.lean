-- Prove2me | Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstFactDecLow
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstFactDecLow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:42:04.338483+00:00
-- url     : https://prove2.me/theorems/b9bceed1-c68e-5912-985d-25e114acdb7d
-- title:
--   Inst Fact Dec Low
-- statement:
--   Definitions and structural lemmas for Inst Fact Dec Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InstFactDecLow.lean

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_f9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndKFinDecayOfGapOfDecAll
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_DecTransport_decLow_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DecTransport
theorem decLow_main : Formalism.FourierDecayAlt.ThreeDimData.DecLow := decLow_holds
instance instFactDecLow : Fact (Formalism.FourierDecayAlt.ThreeDimData.DecLow) := ⟨decLow_main⟩
end GlobalTheory.DecTransport


