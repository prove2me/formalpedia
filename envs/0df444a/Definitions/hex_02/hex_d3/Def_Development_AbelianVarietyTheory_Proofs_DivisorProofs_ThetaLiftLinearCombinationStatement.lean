-- Prove2me | Definitions.hex_02.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombinationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombinationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:30.835058+00:00
-- url     : https://prove2.me/theorems/02d35808-bbf9-5aa9-91bc-1fbf9428736d
-- title:
--   Theta Lift Linear Combination Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Linear Combination Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftLinearCombinationStatement.lean

import Mathlib
import Definitions.hex_55.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombination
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
open scoped Classical


