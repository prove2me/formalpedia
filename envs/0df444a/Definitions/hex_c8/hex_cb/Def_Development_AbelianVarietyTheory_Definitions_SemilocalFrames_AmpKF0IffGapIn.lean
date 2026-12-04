-- Prove2me | Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:16:47.256937+00:00
-- url     : https://prove2.me/theorems/c8cb4c51-2ec8-5ae3-88e2-96132097a7e4
-- title:
--   Amp KF0 Iff Gap In
-- statement:
--   Definitions and structural lemmas for Amp KF0 Iff Gap In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AmpKF0IffGapIn.lean

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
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
namespace GlobalTheory.NoPr.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.ThreeDimData
end GlobalTheory.NoPr.Model
end


