-- Prove2me | Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:11.222618+00:00
-- url     : https://prove2.me/theorems/0108671b-6019-5165-8ad5-5eacc8df4ba2
-- title:
--   Schwartz Valued Double Integral
-- statement:
--   Definitions and structural lemmas for Schwartz Valued Double Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedDoubleIntegral.lean

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_b4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivIntegralSchwartzStatement
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivsStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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
open Classical
namespace GlobalTheory.SchwInt
end GlobalTheory.SchwInt


