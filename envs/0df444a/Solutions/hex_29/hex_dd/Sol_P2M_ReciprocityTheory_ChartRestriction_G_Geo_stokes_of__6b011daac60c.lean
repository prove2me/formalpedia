-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_Geo_stokes_of__6b011daac60c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:25:28.881497+00:00
-- url     : https://prove2.me/submissions/87ed5df8-0310-40b9-9dcf-3fddfba1f1c6

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_1d.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_stokes_of
import Theorems.hex_8a.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOfPotential


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hG : GoodProjExistsStatement) (hBP : ReciprocityTheory.AnForm.M.ByPartsSymmStatement) :
    ReciprocityTheory.ChartRestriction.G.Geo.StokesStatement :=
  stokes_of hE hB hG hBP potOfPotential
end ReciprocityTheory.ChartRestriction.G.Geo
