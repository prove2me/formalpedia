-- Prove2me | Definitions.hex_5f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationGoodModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationGoodModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:59.840497+00:00
-- url     : https://prove2.me/theorems/5f3663a5-88a5-5090-9b9e-1f1fbae0321b
-- title:
--   Adapted Evaluation Good Model
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Good Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationGoodModel.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_2f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExistsStatement
import Definitions.hex_b0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransferStatement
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
open GlobalTheory.Doubling (absE)
open scoped Classical
namespace GlobalTheory.ThetaMajorant
end GlobalTheory.ThetaMajorant
namespace GlobalTheory.ThetaMajorant
end GlobalTheory.ThetaMajorant


