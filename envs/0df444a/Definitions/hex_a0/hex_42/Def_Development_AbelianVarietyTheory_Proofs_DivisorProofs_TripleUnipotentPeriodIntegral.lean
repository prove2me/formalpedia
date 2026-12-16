-- Prove2me | Definitions.hex_a0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:44:40.983126+00:00
-- url     : https://prove2.me/theorems/a042bfd7-34b9-5f4c-a593-98d77e9d5989
-- title:
--   Triple Unipotent Period Integral
-- statement:
--   Definitions and structural lemmas for Triple Unipotent Period Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleUnipotentPeriodIntegral.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_f8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotent
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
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
namespace GlobalTheory.ThK.UnipIntSo
open GlobalTheory.ThKContSmall
end GlobalTheory.ThK.UnipIntSo
end


