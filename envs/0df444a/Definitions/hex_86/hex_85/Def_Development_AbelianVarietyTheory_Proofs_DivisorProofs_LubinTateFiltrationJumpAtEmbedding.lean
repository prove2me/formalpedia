-- Prove2me | Definitions.hex_86.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateFiltrationJumpAtEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateFiltrationJumpAtEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:49.766393+00:00
-- url     : https://prove2.me/theorems/86852f9b-5f30-541d-8a5f-8605d3378192
-- title:
--   Lubin Tate Filtration Jump At Embedding
-- statement:
--   Definitions and structural lemmas for Lubin Tate Filtration Jump At Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateFiltrationJumpAtEmbedding.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTatePeriodFiltrationExactStatement
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingPropertiesStatement
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLubinTatePeriodElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK


