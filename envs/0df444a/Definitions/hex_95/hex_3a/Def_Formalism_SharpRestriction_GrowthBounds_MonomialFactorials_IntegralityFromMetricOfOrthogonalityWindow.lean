-- Prove2me | Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:39:21.108619+00:00
-- url     : https://prove2.me/theorems/953afbef-9fea-5b7d-b3e1-1877a9121870
-- title:
--   Integrality From Metric Of Orthogonality Window
-- statement:
--   Definitions and structural lemmas for Integrality From Metric Of Orthogonality Window, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/IntegralityFromMetricOfOrthogonalityWindow.lean

import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Definitions.hex_2c.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestBCdimOfYbc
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
def OpenConditionsOrthogonal (C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X →
    RestOrth C0 CE1 CE2 X CM ∧ RestWin C0 CE1 CE2 X CM ∧ RestLvlDim C0 CE1 CE2 X
def OrthogonalityWindowLevelDimOnAdmissible (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs CM : ℝ, 1 ≤ CM →
    ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → OpenConditionsOrthogonal C0 CYb Cde Ck CD Cb CE1 CE2 Cc CM X
end Formalism.MainNotions.G.SymmetricFormBlocks
end


