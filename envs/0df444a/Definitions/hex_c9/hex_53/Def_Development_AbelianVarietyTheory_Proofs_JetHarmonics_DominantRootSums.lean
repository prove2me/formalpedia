-- Prove2me | Definitions.hex_c9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DominantRootSums
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DominantRootSums
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:55:31.000857+00:00
-- url     : https://prove2.me/theorems/c953f070-6aee-4c36-9b54-c4122d8d82bc
-- title:
--   Dominant Root Sums
-- statement:
--   Definitions and structural lemmas for Dominant Root Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DominantRootSums.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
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
namespace GlobalTheory.DominantRootSums
end GlobalTheory.DominantRootSums


