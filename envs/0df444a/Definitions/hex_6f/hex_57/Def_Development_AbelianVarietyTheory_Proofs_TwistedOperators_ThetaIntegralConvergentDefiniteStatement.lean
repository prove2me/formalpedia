-- Prove2me | Definitions.hex_6f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralConvergentDefiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralConvergentDefiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:57.535485+00:00
-- url     : https://prove2.me/theorems/6f570eda-b2db-58d3-9098-74dc8826a929
-- title:
--   Theta Integral Convergent Definite Statement
-- statement:
--   Definitions and structural lemmas for Theta Integral Convergent Definite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaIntegralConvergentDefiniteStatement.lean

import Mathlib
import Definitions.hex_b4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralConvergentDefinite
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


