-- Prove2me | Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:07:42.898625+00:00
-- url     : https://prove2.me/theorems/d28a94fb-efe6-5cd9-bf42-bdbe676316a7
-- title:
--   Cusp Form Linear Combination
-- statement:
--   Definitions and structural lemmas for Cusp Form Linear Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLinearCombination.lean

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.CuspFormLin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {d : ℕ}
end GlobalTheory.CuspFormLin


