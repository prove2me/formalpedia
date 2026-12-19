-- Prove2me | Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T14:35:43.768961+00:00
-- url     : https://prove2.me/theorems/b71a6981-95d7-5c2a-8c42-2cf345cca4a4
-- title:
--   Coefficient Congruence Of Twisted Values
-- statement:
--   Definitions and structural lemmas for Coefficient Congruence Of Twisted Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValues.lean

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
namespace GlobalTheory.KZ.CoefVal
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.KZ.CoefVal


