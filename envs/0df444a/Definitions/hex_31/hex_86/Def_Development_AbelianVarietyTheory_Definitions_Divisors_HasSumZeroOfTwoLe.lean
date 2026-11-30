-- Prove2me | Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:09.378184+00:00
-- url     : https://prove2.me/theorems/3186e278-0998-4d7d-af0e-3ef8e12792b1
-- title:
--   Has Sum Zero Of Two Le
-- statement:
--   Definitions and structural lemmas for Has Sum Zero Of Two Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
def mulQ (a : E) : Quotient (unitRel (E := E)) → Quotient (unitRel (E := E)) :=
  Quotient.map (a * ·) (by rintro x y ⟨u, rfl⟩; exact ⟨u, by ring⟩)
abbrev Eis : Type := CyclotomicField 3 ℚ
instance : IsCyclotomicExtension {3} ℚ Eis := CyclotomicField.isCyclotomicExtension 3 ℚ
instance : IsCMField Eis := IsCyclotomicExtension.Rat.isCMField Eis (S := {3}) ⟨3, rfl, by norm_num⟩
section RatL
open GlobalTheory.CMVal.ValEx Rat.HeightOneSpectrum
end RatL
end GlobalTheory.CMVal.ObjModel


