-- Prove2me | Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapPairing
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapPairing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:31:56.360792+00:00
-- url     : https://prove2.me/theorems/bb682864-b88b-51b6-b09b-66e07943fcb1
-- title:
--   Bessel Gap Pairing
-- statement:
--   Definitions and structural lemmas for Bessel Gap Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapPairing.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_79.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapVanishingStatement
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
namespace GlobalTheory
end GlobalTheory


