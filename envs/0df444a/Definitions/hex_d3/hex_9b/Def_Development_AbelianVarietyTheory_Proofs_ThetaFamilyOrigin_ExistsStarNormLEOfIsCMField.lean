-- Prove2me | Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:52:04.344036+00:00
-- url     : https://prove2.me/theorems/d39bc010-cb7d-4ea3-8c3b-db4ba3f2c836
-- title:
--   Exists Star Norm LEOf Is CMField
-- statement:
--   Definitions and structural lemmas for Exists Star Norm LEOf Is CMField, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
namespace GlobalTheory
namespace StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
def normSums : AddSubmonoid E := AddSubmonoid.closure (Set.range fun b : E => σ b * b)
end StarNormBound
end GlobalTheory


