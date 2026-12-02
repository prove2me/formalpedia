-- Prove2me | Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T13:03:56.305824+00:00
-- url     : https://prove2.me/theorems/9a209db3-27cd-567f-bda9-2fe490524254
-- title:
--   Rest Win Of Lvl
-- statement:
--   Definitions and structural lemmas for Rest Win Of Lvl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/RestWinOfLvl.lean

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_ee.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfMinimalVector
import Definitions.hex_26.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FockKSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
def RestWinNum (CM : ℝ) : Prop :=
  ∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b → ∀ J : ℕ,
    J ≤ (X.S C0 CE1 CE2).bPlus →
    b.oPlus ≤ X.L.a ∧ 0 ≤ X.L.Y * D1r C0 CE1 CE2 X CM ∧
    ∃ h : ℕ, X.winA.card ≤ X.p ^ h ∧ J + 1 ≤ X.p ^ h ∧
      (J : ℝ) / X.winA.card +
        (((x0N X.p (aBig X) X.r (2 * X.s + 1) (X.S C0 CE1 CE2).t : ℝ) + (⌊D1r C0 CE1 CE2 X CM⌋ : ℤ) + lgN X.p (aBig X) X.r) +
          (J : ℝ) * h / X.winA.card) / (((⌊X.L.Y * D1r C0 CE1 CE2 X CM⌋ : ℤ) : ℝ) + 1) ≤ 5 / X.L.Y
variable {C0 CE1 CE2 X}
end Formalism.MainNotions.G.GramWindowAlt
end


