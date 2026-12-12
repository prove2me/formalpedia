-- Prove2me | Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopCMulBlk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopCMulBlk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:14:25.778374+00:00
-- url     : https://prove2.me/theorems/5e8f2a50-9a55-538f-b373-ece98896e263
-- title:
--   Top CMul Blk
-- statement:
--   Definitions and structural lemmas for Top CMul Blk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopCMulBlk.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledModelDarbouxWeilActionStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairEmbeddingBlockDiagonalStatement
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesawStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
namespace GlobalTheory.DblWeilSecond
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DblWeilSecond


