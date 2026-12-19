-- Prove2me | Definitions.hex_04.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralUnimodular
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T23:04:43.409764+00:00
-- url     : https://prove2.me/theorems/0493a692-ecb9-588e-9ef4-3f0b2d850e29
-- title:
--   Config AEigen Integral Unimodular
-- statement:
--   Definitions and structural lemmas for Config AEigen Integral Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenIntegralUnimodular.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_54.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfigurationStatement
import Definitions.hex_34.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationHaarIntegralUnfoldingStatement
import Definitions.hex_a0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatibleStatement
import Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerLocalFactorStatement
import Definitions.hex_db.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerGlobalFactorStatement
import Definitions.hex_be.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerUnramifiedStatement
import Definitions.hex_60.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralStatement
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationEigenIntegralStatement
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
namespace GlobalTheory.ThKIwasawa
end GlobalTheory.ThKIwasawa


