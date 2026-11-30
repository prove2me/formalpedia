-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.totalDegree_Eplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:28:24.935036+00:00
-- url     : https://prove2.me/submissions/fc09c157-e4ac-4300-b661-4d2dbe6c5e59

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus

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
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : BlockData N) : (D.Eplus O (r := r)).totalDegree ≤ 2 := by
  unfold BlockData.Eplus
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
  · refine totalDegree_finsetSum_le fun c _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
end Formalism.MainNotions.ColumnSystems.Pf
