-- Prove2me | solution 1 for GlobalTheory.mem_nonzeroLocus_iff_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:46.695306+00:00
-- url     : https://prove2.me/submissions/1736d132-dfaa-4cfb-9a7c-72b6f878bd86

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open LBGerm
variable {M : LB Y}
namespace GlobalTheory
theorem _root_.solution (s : M.Sec) (r : Z ⟶ Y) (z : Z) {k : M.ι} (hk : r z ∈ M.U k) :
    r z ∈ nonzeroLocus s ↔ IsUnit (gs r z _ (s.f k)) := by
  refine ⟨fun h => ?_, fun h => basicOpen_le_nonzeroLocus s k ((isUnit_gs_iff r z _ hk _).1 h)⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 h
  have hjU : r z ∈ M.U j := Y.basicOpen_le _ hj
  have u := (isUnit_gs_iff r z _ hjU _).2 hj
  rw [gs_compat s r z hjU hk] at u
  exact isUnit_of_mul_isUnit_right u
end GlobalTheory
