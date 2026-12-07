-- Prove2me | Definitions.hex_08.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralMeasurableDefinite
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralMeasurableDefinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:11.686304+00:00
-- url     : https://prove2.me/theorems/084f5bda-acbd-58d8-9ee5-12631195ad3f
-- title:
--   Theta Integral Measurable Definite
-- statement:
--   Definitions and structural lemmas for Theta Integral Measurable Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaIntegralMeasurableDefinite.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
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
noncomputable section
namespace GlobalTheory.DefiniteLiftZfin
open Matrix
end GlobalTheory.DefiniteLiftZfin


