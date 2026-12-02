-- Prove2me | Definitions.hex_70.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T12:32:30.730342+00:00
-- url     : https://prove2.me/theorems/707247ca-7659-5c24-8ea1-64a4f2594145
-- title:
--   Positive Of Dimension Change
-- statement:
--   Definitions and structural lemmas for Positive Of Dimension Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PositiveOfDimensionChange.lean

import Definitions.hex_0c.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DirectionsOfPositivePart
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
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
def RestOpen6 (C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X →
    RestBCdim C0 CE1 CE2 X ∧ RestPlusB C0 CE1 CE2 X CM ∧ RestDirQ C0 CE1 CE2 X
def RestOpen6E (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs CM : ℝ, 1 ≤ CM →
    ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → RestOpen6 C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM X
end Formalism.MainNotions.G.SymmetricFormBlocks
end


