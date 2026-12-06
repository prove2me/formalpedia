-- Prove2me | Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:40:00.053223+00:00
-- url     : https://prove2.me/theorems/dadd4638-f3a9-5d18-ab32-e276413e7375
-- title:
--   Twisted Ring Embedding Rows
-- statement:
--   Definitions and structural lemmas for Twisted Ring Embedding Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
namespace GlobalTheory.ThK.PlaneCo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.PlaneCo


