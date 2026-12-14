-- Prove2me | Definitions.hex_12.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerEvaluationThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerEvaluationThetaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:04:22.754953+00:00
-- url     : https://prove2.me/theorems/12a2f82c-d927-56c9-87dd-ab5a544c2796
-- title:
--   Config AStabilizer Evaluation Theta Statement
-- statement:
--   Definitions and structural lemmas for Config AStabilizer Evaluation Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerEvaluationThetaStatement.lean

import Mathlib
import Definitions.hex_1e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerEvaluationTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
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


