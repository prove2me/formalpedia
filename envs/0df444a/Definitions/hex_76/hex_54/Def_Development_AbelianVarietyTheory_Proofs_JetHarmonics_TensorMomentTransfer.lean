-- Prove2me | Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransfer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:16:57.075206+00:00
-- url     : https://prove2.me/theorems/7654aa4b-9c69-5542-99a6-38a22b8961b8
-- title:
--   Tensor Moment Transfer
-- statement:
--   Definitions and structural lemmas for Tensor Moment Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentTransfer.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
import Definitions.hex_1c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompareStatement
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorBesselTransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.BesselPairing
end GlobalTheory.BesselPairing


