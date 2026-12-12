-- Prove2me | Definitions.hex_1e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerEvaluationTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerEvaluationTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:35.5477+00:00
-- url     : https://prove2.me/theorems/1ef5dd5d-83c4-5ea8-8061-eb4c596b0aa5
-- title:
--   Config AStabilizer Evaluation Theta
-- statement:
--   Definitions and structural lemmas for Config AStabilizer Evaluation Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerEvaluationTheta.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundFiniteFamilyStatement
import Definitions.hex_7b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaRealStatement
import Definitions.hex_72.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFiniteStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobalStatement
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
namespace GlobalTheory.XTermBound
end GlobalTheory.XTermBound
end


