-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.pi_single_one_mem_hStd
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:59:45.812616+00:00
-- url     : https://prove2.me/submissions/8ccf7fe0-b282-4c15-9827-7c6e826cf194

import Definitions.hex_02.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OrthogonalProjectorMulVecConjugate
import Definitions.hex_d9.hex_3c.Def_ReciprocityTheory_SemistableReduction_DegAddHolds
import Definitions.hex_ef.hex_24.Def_ReciprocityTheory_SemistableReduction_SemiDegB
import Definitions.hex_31.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SingleMemStandardLattice
import Theorems.hex_ec.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_T0_mem_standardLattice_iff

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
theorem _root_.solution (i : Fin r) : (Pi.single i (1 : K) : Fin r → K) ∈ hStd K r := by
  rw [mem_standardLattice_iff]
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Pi.single_apply, h]⟩
end ReciprocityTheory.ChartRestriction.G.T0
