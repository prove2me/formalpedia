-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.det_luD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:28:59.918346+00:00
-- url     : https://prove2.me/submissions/31d03af5-c9b5-487a-93dd-2487961b06bc

import Mathlib
import Definitions.hex_39.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfA
import Theorems.hex_34.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_det_of_key
import Theorems.hex_f8.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_key_injective
import Theorems.hex_11.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_toMatrix_luD_zero
import Theorems.hex_c6.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_toMatrix_luD_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution (w : Ix ι r → ℂ) :
    LinearMap.det (luD w) = ∏ i : Ix ι r, if i.2.2 < i.2.1 then w (i.1, i.2.2, i.2.2) else 1 := by
  rw [← LinearMap.det_toMatrix', det_of_key _ (key (r := r) (Fintype.equivFin ι))
    (key_injective _) (fun i j h => toMatrix_luD_zero _ w i j h)]
  exact Finset.prod_congr rfl fun i _ => toMatrix_luD_diag w i
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
