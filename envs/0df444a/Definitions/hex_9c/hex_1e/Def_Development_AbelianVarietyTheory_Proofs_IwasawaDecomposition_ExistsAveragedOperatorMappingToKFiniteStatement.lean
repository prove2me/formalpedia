-- Prove2me | Definitions.hex_9c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFiniteStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:40:55.764996+00:00
-- url     : https://prove2.me/theorems/9c1e947d-c9d2-5238-81c2-779b668df5ba
-- title:
--   Exists Averaged Operator Mapping To KFinite Statement
-- statement:
--   Definitions and structural lemmas for Exists Averaged Operator Mapping To KFinite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAveragedOperatorMappingToKFiniteStatement.lean

import Mathlib
import Definitions.hex_25.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAveragedOperatorMappingToKFinite
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology


