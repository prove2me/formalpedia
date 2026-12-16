-- Prove2me | Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:39.209178+00:00
-- url     : https://prove2.me/theorems/3d737212-c29c-5ca9-995d-170ca67aaa88
-- title:
--   Theta Integral Linear Statement
-- statement:
--   Definitions and structural lemmas for Theta Integral Linear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLinearStatement.lean

import Mathlib
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinear
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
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


