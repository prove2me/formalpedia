-- Prove2me | Definitions.hex_eb.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ThresholdsMonoNormalized
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ThresholdsMonoNormalized
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:27:25.922403+00:00
-- url     : https://prove2.me/theorems/ebbf1953-41b7-506b-b9a7-fe85bcadde3a
-- title:
--   Thresholds Mono Normalized
-- statement:
--   Definitions and structural lemmas for Thresholds Mono Normalized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ThresholdsMonoNormalized.lean

import Definitions.hex_0c.hex_18.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOpenConditions
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
def RestOpen4 (C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X →
    RestBCdim C0 CE1 CE2 X ∧ RestPlusA C0 CE1 CE2 X CM ∧ RestPlusB C0 CE1 CE2 X CM ∧ RestDir C0 CE1 CE2 X
def RestOpen4E (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs CM : ℝ, 1 ≤ CM →
    ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → RestOpen4 C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM X
end Formalism.MainNotions.G.SymmetricFormBlocks
end


