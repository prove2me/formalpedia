-- Prove2me | Definitions.hex_fa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:46.524184+00:00
-- url     : https://prove2.me/theorems/fa0446af-7d2c-5d0d-b2da-891686df784b
-- title:
--   Pos Def Map Embedding Of Positive At Place
-- statement:
--   Definitions and structural lemmas for Pos Def Map Embedding Of Positive At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefMapEmbeddingOfPositiveAtPlace.lean

import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
namespace GlobalTheory.AmbTiePosDef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end GlobalTheory.AmbTiePosDef


