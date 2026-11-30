-- Prove2me | Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:33:41.790064+00:00
-- url     : https://prove2.me/theorems/f1dcd041-ec97-463a-95ba-74cd53ee7739
-- title:
--   Coarse Degree Alternative
-- statement:
--   Definitions and structural lemmas for Coarse Degree Alternative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
section Plug
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
def eps (X : Loc) (C0 : ℝ) : ℝ := X.N1 * X.La C0 / X.k
end Plug
end Formalism.MainNotions.ColumnSystems.Pf


