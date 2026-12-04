-- Prove2me | Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExists
-- name    : Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:04.351887+00:00
-- url     : https://prove2.me/theorems/0728b4a7-e739-54dd-8949-46dd74479623
-- title:
--   Smith Normal Form Exists
-- statement:
--   Definitions and structural lemmas for Smith Normal Form Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SmithNormalFormExists.lean

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.InertZeta
namespace GlobalTheory.CompanionTheory.InertSmith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.CompanionTheory.InertSmith
end


