-- Prove2me | Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:12.268315+00:00
-- url     : https://prove2.me/theorems/e7a7ea9e-dbf7-54a4-9310-b5192697e938
-- title:
--   Imports Last Side
-- statement:
--   Definitions and structural lemmas for Imports Last Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsLastSide.lean

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_5a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMulStatement
import Definitions.hex_5d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
namespace GlobalTheory.PolyShapeFinite
end GlobalTheory.PolyShapeFinite


