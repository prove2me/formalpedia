-- Prove2me | Definitions.hex_56.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:59:14.992578+00:00
-- url     : https://prove2.me/theorems/56a834ef-8d9f-5d53-b28b-8298a97b54a6
-- title:
--   Card Special Unitary Split Eq SL
-- statement:
--   Definitions and structural lemmas for Card Special Unitary Split Eq SL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSpecialUnitarySplitEqSL.lean

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
namespace GlobalTheory.TamOne
section SplitPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation3 "K⁺" => maximalRealSubfield E
theorem galGroup_int : IsGaloisGroup (E ≃ₐ[K⁺] E) (𝓞 K⁺) (𝓞 E) :=
  IsGaloisGroup.of_isFractionRing _ _ _ K⁺ E
attribute [local instance] galGroup_int
end SplitPlace
end GlobalTheory.TamOne


