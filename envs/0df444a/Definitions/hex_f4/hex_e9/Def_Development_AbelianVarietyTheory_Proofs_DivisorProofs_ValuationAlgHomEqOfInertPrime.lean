-- Prove2me | Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:46.915279+00:00
-- url     : https://prove2.me/theorems/f4e9008a-04c0-5f08-98c0-d39486e884f7
-- title:
--   Valuation Alg Hom Eq Of Inert Prime
-- statement:
--   Definitions and structural lemmas for Valuation Alg Hom Eq Of Inert Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgHomEqOfInertPrime.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace GlobalTheory.InertConjVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def phiO (φ : E →ₐ[F] E) : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (φ : E →+* E)
end GlobalTheory.InertConjVal


