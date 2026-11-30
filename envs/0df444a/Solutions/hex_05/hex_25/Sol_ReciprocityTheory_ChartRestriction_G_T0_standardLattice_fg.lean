-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.standardLattice_fg
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:07:32.849065+00:00
-- url     : https://prove2.me/submissions/4f3871bc-ee38-4ffc-b4d0-2251f4ff5f53

import Definitions.hex_02.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OrthogonalProjectorMulVecConjugate
import Definitions.hex_d9.hex_3c.Def_ReciprocityTheory_SemistableReduction_DegAddHolds
import Definitions.hex_ef.hex_24.Def_ReciprocityTheory_SemistableReduction_SemiDegB
import Definitions.hex_31.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SingleMemStandardLattice
import Theorems.hex_79.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_T0_hStd_eq_span_pi_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open Matrix NumberField
open scoped ComplexOrder
variable {K : Type} [Field K] [NumberField K] {r k : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.T0
theorem _root_.solution : (hStd K r).FG := by
  rw [hStd_eq_span_pi_single]
  exact Submodule.fg_span (Set.finite_range _)
end ReciprocityTheory.ChartRestriction.G.T0
