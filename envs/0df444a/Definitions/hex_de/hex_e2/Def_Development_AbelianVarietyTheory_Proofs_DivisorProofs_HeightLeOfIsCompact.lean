-- Prove2me | Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:10:22.420388+00:00
-- url     : https://prove2.me/theorems/dee240f6-1f4b-5578-91d2-c8e732b99bb2
-- title:
--   Height Le Of Is Compact
-- statement:
--   Definitions and structural lemmas for Height Le Of Is Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompact.lean

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
namespace GlobalTheory.HeightBound
end GlobalTheory.HeightBound


