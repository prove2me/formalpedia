-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.PullbackSections.coeff_tay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:38.069011+00:00
-- url     : https://prove2.me/submissions/04a0eb0c-5c81-4d03-85fc-1018267b2499

import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped ContDiff
variable {g : ℕ}
theorem solution (θ : (Fin g → ℂ) → ℂ) (s : Multiset (Fin g → ℂ)) (n : Fin 1 × Fin g →₀ ℕ) :
    coeff n (tay θ s) = mD θ 0 (dirs n + s) / fct n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
