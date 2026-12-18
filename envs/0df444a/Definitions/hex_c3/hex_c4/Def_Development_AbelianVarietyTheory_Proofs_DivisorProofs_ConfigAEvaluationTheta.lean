-- Prove2me | Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:53:02.639609+00:00
-- url     : https://prove2.me/theorems/c3c419e1-f472-5b64-8a28-ec263c1da6bb
-- title:
--   Config AEvaluation Theta
-- statement:
--   Definitions and structural lemmas for Config AEvaluation Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationTheta.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_98.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationTripleUnfoldingStatement
import Definitions.hex_8d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstEvalCharCompatStatement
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
noncomputable section
namespace GlobalTheory.ThKNScalar
section
open scoped Classical
end
end GlobalTheory.ThKNScalar
end


