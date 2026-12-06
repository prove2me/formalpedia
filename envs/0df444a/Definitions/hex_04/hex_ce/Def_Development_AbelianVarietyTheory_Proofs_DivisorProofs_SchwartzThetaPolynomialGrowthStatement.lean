-- Prove2me | Definitions.hex_04.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzThetaPolynomialGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzThetaPolynomialGrowthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:18.619975+00:00
-- url     : https://prove2.me/theorems/04ce468f-3e35-5070-8d02-2e195493438c
-- title:
--   Schwartz Theta Polynomial Growth Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Theta Polynomial Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzThetaPolynomialGrowthStatement.lean

import Mathlib
import Definitions.hex_8b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzThetaPolynomialGrowth
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical


