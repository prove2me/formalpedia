-- Prove2me | Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:49:25.91849+00:00
-- url     : https://prove2.me/theorems/139af825-05b4-5028-88dc-3bfb71f3158b
-- title:
--   Rel Index Ne Zero Open Compact
-- statement:
--   Definitions and structural lemmas for Rel Index Ne Zero Open Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOpenCompact.lean

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_b3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolConjEqOneOfMassCNeZero
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_f6.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetFoldIntermediateSubgroupStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassNeZeroOfMemSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
noncomputable section
open scoped Classical
namespace GlobalTheory.LKCountPoint
section Gen
variable {G : Type} [Group G]
end Gen
section Prod
variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
end Prod
section Core
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
end Core
end GlobalTheory.LKCountPoint


