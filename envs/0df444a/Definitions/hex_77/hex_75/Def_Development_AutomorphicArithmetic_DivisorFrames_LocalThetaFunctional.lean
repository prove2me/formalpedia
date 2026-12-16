-- Prove2me | Definitions.hex_77.hex_75.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaFunctional
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalThetaFunctional
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:13:46.24448+00:00
-- url     : https://prove2.me/theorems/77755a48-6dd0-5f26-abb7-435364866a2d
-- title:
--   Local Theta Functional
-- statement:
--   Definitions and structural lemmas for Local Theta Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalThetaFunctional.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_69.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterAndTranslationCoordsSurjectivStatement
import Definitions.hex_4d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryConjugate
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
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
open GlobalTheory.ConeSmallUnf


