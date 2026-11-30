-- Prove2me | Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:39:22.474892+00:00
-- url     : https://prove2.me/theorems/a86b4dd0-2190-4e3a-957b-497fadbd3d83
-- title:
--   Ia
-- statement:
--   Definitions and structural lemmas for Ia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/Ia.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace GlobalTheory.RowLatXS
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
def Ia (Λ : Submodule (𝓞 E) S.V) (F : Formalism.MainNotions.S.FlagG S r T) (a : Fin r) : Submodule (𝓞 E) E :=
  Submodule.span (𝓞 E) {t | ∃ x ∈ Λ, x ∈ F.Xa (a.val + 1) ∧ F.coefX x a = t}
end GlobalTheory.RowLatXS


