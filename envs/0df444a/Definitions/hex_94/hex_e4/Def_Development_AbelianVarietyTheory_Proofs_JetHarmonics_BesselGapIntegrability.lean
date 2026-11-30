-- Prove2me | Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapIntegrability
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapIntegrability
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:02.862153+00:00
-- url     : https://prove2.me/theorems/94e4c615-814a-4d3b-b3dc-7f24c42b222e
-- title:
--   Bessel Gap Integrability
-- statement:
--   Definitions and structural lemmas for Bessel Gap Integrability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapIntegrability.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_79.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapVanishingStatement
import Definitions.hex_5b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapPairingStatement
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapGrowthBoundStatement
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


