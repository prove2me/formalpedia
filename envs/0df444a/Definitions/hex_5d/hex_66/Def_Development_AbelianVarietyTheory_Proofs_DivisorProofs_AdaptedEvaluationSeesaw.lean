-- Prove2me | Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesaw
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesaw
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:07:27.236773+00:00
-- url     : https://prove2.me/theorems/5d66042f-44b7-5c34-a31e-e3f6b7002cab
-- title:
--   Adapted Evaluation Seesaw
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Seesaw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationSeesaw.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtensionStatement
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatibleStatement
import Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGoodStatement
import Definitions.hex_15.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMapExistsSignatureModelsStatement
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
namespace GlobalTheory.ThK.IsoComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.IsoComp


