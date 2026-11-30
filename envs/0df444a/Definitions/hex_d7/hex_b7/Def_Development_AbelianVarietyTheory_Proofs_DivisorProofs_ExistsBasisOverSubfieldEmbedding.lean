-- Prove2me | Definitions.hex_d7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOverSubfieldEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOverSubfieldEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:41.373158+00:00
-- url     : https://prove2.me/theorems/d7b7f52f-3992-54a1-b925-62d8179f2692
-- title:
--   Exists Basis Over Subfield Embedding
-- statement:
--   Definitions and structural lemmas for Exists Basis Over Subfield Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisOverSubfieldEmbedding.lean

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTheoremOfResolutionGaga
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical


