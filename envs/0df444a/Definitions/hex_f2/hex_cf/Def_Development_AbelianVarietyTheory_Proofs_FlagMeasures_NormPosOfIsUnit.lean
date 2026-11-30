-- Prove2me | Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:05:26.776052+00:00
-- url     : https://prove2.me/theorems/f2cf61ee-5681-505d-be63-537b20984ead
-- title:
--   Norm Pos Of Is Unit
-- statement:
--   Definitions and structural lemmas for Norm Pos Of Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.Count.Cartan
variable {n : ℕ}
end GlobalTheory.Count.Cartan


