-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_PivotMinorFlag_full_fd47ca0e2eb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:04:20.008815+00:00
-- url     : https://prove2.me/submissions/51062db2-48da-40c9-a001-7fe651c83031

import Mathlib
import Definitions.hex_26.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPivotMinorFlag
import Definitions.hex_8d.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPivotMinorFlag
import Theorems.hex_57.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_pivotMinor_eq_flagMinor_63644bd2805c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PivotMinorFlag
theorem _root_.solution : PivotMinorFlag.Statement := by
  intro R _ n M a b hab
  exact ⟨⟨Finset.univ.image (pivotCols a b), card_image_pivotCols a b hab⟩, pivotMinor_eq_flagMinor M a b hab⟩
end PivotMinorFlag
end GroundTheory.Heights₂.Heights.LowerBoundFree
