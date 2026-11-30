-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.symm_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:41:38.812976+00:00
-- url     : https://prove2.me/submissions/7711b67b-2ad4-464d-9d44-d355fe4f7ab2

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_dd.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_intersection_symmetric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (F : Type*) [Field F] (ι : K → Type*) [∀ k, Fintype (ι k)] : SymmStatement F ι := by
  intro I hI V n L σ hV
  exact intersection_symmetric hI n V L σ hV
end ReciprocityTheory.ChartRestriction.G.AI.I1
