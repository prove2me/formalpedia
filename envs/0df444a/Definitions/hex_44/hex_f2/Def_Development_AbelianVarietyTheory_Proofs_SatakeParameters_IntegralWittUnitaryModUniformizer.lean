-- Prove2me | Definitions.hex_44.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittUnitaryModUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWittUnitaryModUniformizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:41.489396+00:00
-- url     : https://prove2.me/theorems/44f2669b-c4b4-50ea-b48c-5276f45a3580
-- title:
--   Integral Witt Unitary Mod Uniformizer
-- statement:
--   Definitions and structural lemmas for Integral Witt Unitary Mod Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWittUnitaryModUniformizer.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_d2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLimitDvdUniformizerPowCauchyStatement
import Definitions.hex_23.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGroupNewtonLiftStepStatement
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianIntegralVectorsPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.Hk3.IntWittBase
open Formalism.UG GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.IntWittBase


