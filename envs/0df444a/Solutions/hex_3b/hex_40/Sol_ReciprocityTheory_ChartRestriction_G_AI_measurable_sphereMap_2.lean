-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AI.measurable_sphereMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:32.915485+00:00
-- url     : https://prove2.me/submissions/9a91106a-00b6-47cb-ba44-eada776ee50a

import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI
theorem solution (L : E3 ≃ₗᵢ[ℝ] E3) :
    Measurable (fun n : S2 => (⟨L n, by simp⟩ : S2)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
