-- Prove2me | Definitions.hex_44.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarUnfolding
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:43.013293+00:00
-- url     : https://prove2.me/theorems/44df27e0-abae-5def-baa3-01c784a87a56
-- title:
--   Seesaw Evaluation Haar Unfolding
-- statement:
--   Definitions and structural lemmas for Seesaw Evaluation Haar Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarUnfolding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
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
noncomputable section
namespace GlobalTheory.ConeFinSlices
open GlobalTheory.XTermFinParts
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ConeFinSlices
namespace GlobalTheory.ConeFinSlices
open GlobalTheory.XTermFinParts
end GlobalTheory.ConeFinSlices
end


