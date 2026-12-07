-- Prove2me | Definitions.hex_f9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnipotentEmbeddingsExist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnipotentEmbeddingsExist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:26:55.561297+00:00
-- url     : https://prove2.me/theorems/f92122ae-23ef-5a8c-ab97-8f484317d1bb
-- title:
--   Local Unipotent Embeddings Exist
-- statement:
--   Definitions and structural lemmas for Local Unipotent Embeddings Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnipotentEmbeddingsExist.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_7b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoWEqZero
import Definitions.hex_cf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnipotentAdditive
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeHermitianSkewStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LinWCoords
end GlobalTheory.LinWCoords


