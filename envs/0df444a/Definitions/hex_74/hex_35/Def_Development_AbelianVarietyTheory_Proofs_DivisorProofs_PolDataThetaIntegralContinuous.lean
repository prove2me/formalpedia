-- Prove2me | Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:20.579911+00:00
-- url     : https://prove2.me/theorems/74354de8-d151-503c-be73-bbea4bfbb7a1
-- title:
--   Pol Data Theta Integral Continuous
-- statement:
--   Definitions and structural lemmas for Pol Data Theta Integral Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataThetaIntegralContinuous.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_38.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralsContinuousAutomorphicStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK
end GlobalTheory.ThK


