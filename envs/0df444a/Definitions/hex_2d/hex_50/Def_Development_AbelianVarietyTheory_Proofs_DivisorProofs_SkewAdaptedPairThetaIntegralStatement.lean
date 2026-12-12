-- Prove2me | Definitions.hex_2d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairThetaIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairThetaIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:42:58.615255+00:00
-- url     : https://prove2.me/theorems/2d506bc6-5dd4-5bf3-824a-754e6ef68103
-- title:
--   Skew Adapted Pair Theta Integral Statement
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Theta Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairThetaIntegralStatement.lean

import Mathlib
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairThetaIntegral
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


