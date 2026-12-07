-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AI.I1.inh_single_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:36.283415+00:00
-- url     : https://prove2.me/submissions/f5caab65-3c2d-4639-9104-23b7e35f3671

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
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
theorem solution (m : ℕ) : (Pi.single () m : Unit → ℕ) = fun _ => m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
