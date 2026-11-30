-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:24:45.784821+00:00
-- url     : https://prove2.me/submissions/904a3fc6-cb1d-4d86-a842-d2780e87dd63

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}
namespace PositivityTheory.UnitarySelfGeneration.UnitProductCombination
theorem _root_.solution (u : H.Sec) {i j : H.ι} (h : ((H.U i ⊓ H.U j : M.Z.Opens) : Set M.Z).Nonempty) :
    valF M.pt (H.U i) (u.f i) = valF M.pt (H.U i ⊓ H.U j) (H.g i j).val * valF M.pt (H.U j) (u.f j) := by
  have e := congrArg (M.res _ h) (u.compat i j)
  rw [map_mul, M.res_apply, M.res_apply, M.res_apply] at e
  exact (M.valF_resG inf_le_left h _).symm.trans (e.trans (congrArg _ (M.valF_resG inf_le_right h _)))
end PositivityTheory.UnitarySelfGeneration.UnitProductCombination
