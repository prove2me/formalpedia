-- Prove2me | Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:20:28.348935+00:00
-- url     : https://prove2.me/theorems/4a127cc7-6fe0-5158-b97f-d1f902e4b3f2
-- title:
--   Height Le Of Is Compact Statement
-- statement:
--   Definitions and structural lemmas for Height Le Of Is Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompactStatement.lean

import Mathlib
import Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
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


