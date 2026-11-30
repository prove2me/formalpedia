-- Prove2me | Definitions.hex_16.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRestrictionVanishingPreservedByOperator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRestrictionVanishingPreservedByOperator
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:27:03.05555+00:00
-- url     : https://prove2.me/theorems/16bc3183-4b92-4d54-a047-3be35ec5aabd
-- title:
--   Levi Restriction Vanishing Preserved By Operator
-- statement:
--   Definitions and structural lemmas for Levi Restriction Vanishing Preserved By Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviRestrictionVanishingPreservedByOperator.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
namespace GlobalTheory.LeviDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
end GlobalTheory.LeviDeriv
end


