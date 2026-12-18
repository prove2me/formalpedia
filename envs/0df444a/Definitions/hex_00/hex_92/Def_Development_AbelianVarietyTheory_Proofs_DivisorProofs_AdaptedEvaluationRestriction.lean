-- Prove2me | Definitions.hex_00.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestriction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:17:35.16883+00:00
-- url     : https://prove2.me/theorems/0092eede-cb20-5b94-aab7-046c83020301
-- title:
--   Adapted Evaluation Restriction
-- statement:
--   Definitions and structural lemmas for Adapted Evaluation Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_85.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSkewComplement
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluationStatement
import Definitions.hex_7d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelIntertwinesStatement
import Definitions.hex_fa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelSupportStatement
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEquivarianceStatement
import Definitions.hex_d2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelVanishingStatement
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
namespace GlobalTheory.ThKExpandX
end GlobalTheory.ThKExpandX


