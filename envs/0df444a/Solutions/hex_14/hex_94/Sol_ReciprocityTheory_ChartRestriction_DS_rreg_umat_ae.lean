-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rreg_umat_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:33:22.32166+00:00
-- url     : https://prove2.me/submissions/3976f8e7-fbe4-4a18-9055-b07fa094d7ce

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
import Theorems.hex_a0.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_unitary_eq
import Theorems.hex_3f.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegularGroup_eq_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (y : Formalism.REAL.UJ ε) (f : L2 ε) :
    (rreg ε (Formalism.MainNotions.S.umat y) f : Formalism.REAL.UJ ε → ℂ) =ᵐ[Formalism.REAL.muG ε] fun x => f (x * y) := by
  rw [rightRegular_unitary_eq, rightRegularGroup_eq_comp]
  exact Lp.coeFn_compMeasurePreserving _ _
end ReciprocityTheory.ChartRestriction.DS
