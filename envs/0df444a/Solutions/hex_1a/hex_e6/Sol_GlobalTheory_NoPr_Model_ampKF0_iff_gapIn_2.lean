-- Prove2me | solution 2 for GlobalTheory.NoPr.Model.ampKF0_iff_gapIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:09.244871+00:00
-- url     : https://prove2.me/submissions/7ba0dae0-cd77-4e26-94f5-9074d29c147d

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.NoPr GlobalTheory.NoPr.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.ThreeDimData
namespace GlobalTheory.NoPr.Model
theorem _root_.solution : AmpKF0 ↔ GlobalTheory.GapIn.AmpKF0 := Iff.rfl
end GlobalTheory.NoPr.Model
