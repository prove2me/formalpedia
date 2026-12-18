-- Prove2me | Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationThetaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:53.763513+00:00
-- url     : https://prove2.me/theorems/c63ba6f3-79c7-5991-8940-0c4e683897ad
-- title:
--   Config AEvaluation Theta Statement
-- statement:
--   Definitions and structural lemmas for Config AEvaluation Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationThetaStatement.lean

import Mathlib
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


