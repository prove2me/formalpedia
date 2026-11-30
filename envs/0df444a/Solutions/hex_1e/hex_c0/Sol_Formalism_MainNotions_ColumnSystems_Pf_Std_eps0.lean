-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.eps0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:59:25.660712+00:00
-- url     : https://prove2.me/submissions/c59894f6-85ca-485d-ab1b-61ae5df5c19c

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_a0.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps_ge
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (h : Std C0 Cde CE1 CE2 H X) : 0 ≤ eps X C0 := by
  have hk : 0 < X.k := by linarith [h.k5]
  exact le_trans (by positivity) h.eps_ge
end Std
end Formalism.MainNotions.ColumnSystems.Pf
