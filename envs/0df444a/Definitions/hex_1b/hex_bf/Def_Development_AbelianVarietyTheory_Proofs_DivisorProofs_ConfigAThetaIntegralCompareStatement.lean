-- Prove2me | Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompareStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:02:18.806696+00:00
-- url     : https://prove2.me/theorems/1bbf3678-bc07-5f93-a199-e6dbe1a82afc
-- title:
--   Config ATheta Integral Compare Statement
-- statement:
--   Definitions and structural lemmas for Config ATheta Integral Compare Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaIntegralCompareStatement.lean

import Mathlib
import Definitions.hex_8e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompare
import Mathlib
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


