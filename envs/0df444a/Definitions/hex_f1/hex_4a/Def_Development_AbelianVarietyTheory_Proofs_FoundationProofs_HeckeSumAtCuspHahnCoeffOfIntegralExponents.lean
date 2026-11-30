-- Prove2me | Definitions.hex_f1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponents
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumAtCuspHahnCoeffOfIntegralExponents
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:51.432976+00:00
-- url     : https://prove2.me/theorems/f14ab656-1170-56f3-bc0c-e2c3eb494eaf
-- title:
--   Hecke Sum At Cusp Hahn Coeff Of Integral Exponents
-- statement:
--   Definitions and structural lemmas for Hecke Sum At Cusp Hahn Coeff Of Integral Exponents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumAtCuspHahnCoeffOfIntegralExponents.lean

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
namespace GlobalTheory.HeckeInt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
end GlobalTheory.HeckeInt


