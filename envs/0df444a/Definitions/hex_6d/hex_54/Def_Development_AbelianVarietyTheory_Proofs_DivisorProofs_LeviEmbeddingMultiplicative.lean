-- Prove2me | Definitions.hex_6d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:18.128419+00:00
-- url     : https://prove2.me/theorems/6d5434f4-dd09-5ecd-98fe-3dbd5a317db8
-- title:
--   Levi Embedding Multiplicative
-- statement:
--   Definitions and structural lemmas for Levi Embedding Multiplicative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingMultiplicative.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_19.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitianStatement
import Definitions.hex_9c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementFormRestrictStatement
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerateStatement
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuousStatement
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosedStatement
import Definitions.hex_0a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.LeviSec
end GlobalTheory.LeviSec
end


