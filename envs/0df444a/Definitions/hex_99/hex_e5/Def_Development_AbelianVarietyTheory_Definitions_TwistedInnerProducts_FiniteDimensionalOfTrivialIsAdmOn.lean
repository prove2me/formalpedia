-- Prove2me | Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:56:13.732578+00:00
-- url     : https://prove2.me/theorems/99e5affb-3628-4747-ab97-4cbf8a45cb51
-- title:
--   Finite Dimensional Of Trivial Is Adm On
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Of Trivial Is Adm On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.LinRed.Model
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.LinRed.Model
end


