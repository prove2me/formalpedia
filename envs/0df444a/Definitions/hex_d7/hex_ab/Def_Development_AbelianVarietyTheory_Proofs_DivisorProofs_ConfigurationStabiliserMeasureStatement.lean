-- Prove2me | Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:36:11.65918+00:00
-- url     : https://prove2.me/theorems/d7abcd97-9d38-5218-b848-c1e182ddb9e8
-- title:
--   Configuration Stabiliser Measure Statement
-- statement:
--   Definitions and structural lemmas for Configuration Stabiliser Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserMeasureStatement.lean

import Mathlib
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasure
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


