-- Prove2me | Definitions.hex_4c.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T12:46:23.099156+00:00
-- url     : https://prove2.me/theorems/4c007e2a-5bda-5e7a-87c6-1c794b84a6ee
-- title:
--   Symmetry Window On Admissible
-- statement:
--   Definitions and structural lemmas for Symmetry Window On Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowOnAdmissible.lean

import Definitions.hex_56.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowLevelDimOnAdmissible
import Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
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
def SymmetryWindowConditions (C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → RestSymm C0 CE1 CE2 X ∧ RestWin C0 CE1 CE2 X CM
def SymmetryWindowOnAdmissible (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs CM : ℝ, 1 ≤ CM →
    ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → SymmetryWindowConditions C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM X
end Formalism.MainNotions.G.SymmetricFormBlocks
end


