-- Prove2me | Definitions.hex_7a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPairStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:05:44.619006+00:00
-- url     : https://prove2.me/theorems/7af4662a-d643-5e76-b1d6-7a000f2e5b42
-- title:
--   Skew Adapted Plane Pair Of Pair Statement
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Pair Of Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPairStatement.lean

import Mathlib
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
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


