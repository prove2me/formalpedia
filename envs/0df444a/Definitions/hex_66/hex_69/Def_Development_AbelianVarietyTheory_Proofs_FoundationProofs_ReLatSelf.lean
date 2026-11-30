-- Prove2me | Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:38:59.934901+00:00
-- url     : https://prove2.me/theorems/66695b1b-8d53-4d17-9ff5-f8300e50bf86
-- title:
--   Re Lat Self
-- statement:
--   Definitions and structural lemmas for Re Lat Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReLatSelf.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VolRatioCompare
open NumberField Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def reLat (V : HSpace E) (L : Submodule (𝓞 E) V.V) (h1 : Submodule.IsLattice E L)
    (h2 : Formalism.HermitianLatticesTheory.IsUnimodular V.hT L) : HSpace E :=
  { V with L0 := L, standardTuple_isLattice := h1, baseLattice_isUnimodular := h2 }
end GlobalTheory.VolRatioCompare


