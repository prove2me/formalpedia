-- Prove2me | Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:09:49.159789+00:00
-- url     : https://prove2.me/theorems/fbf6aa42-76b6-4a75-b75d-65288c64d141
-- title:
--   Is Primitive Hecke LFunction Inv Of Trivial On Max Real
-- statement:
--   Definitions and structural lemmas for Is Primitive Hecke LFunction Inv Of Trivial On Max Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal.lean

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlace
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
noncomputable section
namespace GlobalTheory.CMVal.InvConj
open Formalism.L2.Host Formalism.L2.Host.CT
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.CMVal.InvConj
namespace GlobalTheory.CMVal.InvConj
open Formalism.L2.Host Formalism.L2.Host.CT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev conjE : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
end GlobalTheory.CMVal.InvConj


