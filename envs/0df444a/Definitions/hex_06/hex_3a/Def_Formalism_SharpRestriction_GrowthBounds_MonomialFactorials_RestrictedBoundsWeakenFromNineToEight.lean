-- Prove2me | Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:25.274091+00:00
-- url     : https://prove2.me/theorems/063a889b-9b7e-551d-82fe-9808c8529251
-- title:
--   Restricted Bounds Weaken From Nine To Eight
-- statement:
--   Definitions and structural lemmas for Restricted Bounds Weaken From Nine To Eight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestrictedBoundsWeakenFromNineToEight.lean

import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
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
def RestOpen9 (C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X →
    RestBClvl C0 CE1 CE2 X ∧ RestOrth C0 CE1 CE2 X CM ∧ RestWin C0 CE1 CE2 X CM ∧ RestLvlDim C0 CE1 CE2 X
def RestOpen9E (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs CM : ℝ, 1 ≤ CM →
    ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → RestOpen9 C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM X
end Formalism.MainNotions.G.SymmetricFormBlocks
end


