-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.stokes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:35.744471+00:00
-- url     : https://prove2.me/submissions/be74ac76-c2b8-4e99-b15d-7c8b9b864939

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes
import Theorems.hex_49.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pointsIntegral_degree_zero_eq_mongeAmpereIntegral
import Theorems.hex_61.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_smooth_diag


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
    (hG : GoodProjExistsStatement) (hBP : ReciprocityTheory.AnForm.M.ByPartsSymmStatement)
    (hPot : PotOfPotentialStatement) : ReciprocityTheory.ChartRestriction.G.Geo.StokesStatement := by
  intro K _ ι _ P n L C C' hP hL hC hC' hC0 hC'0
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE (e := n + 1) hP
  exact (pointsIntegral_degree_zero_eq_mongeAmpereIntegral hE hB hG R hP hL hC hC' hC0 hC'0).trans
    ((hBP R.A _ _ (smooth_diag R hC hC0) (smooth_diag R hC' hC'0) _
      (fun i => hPot K ι P J (n + 1) R (L i) (hL i))).trans
      (pointsIntegral_degree_zero_eq_mongeAmpereIntegral hE hB hG R hP hL hC' hC hC'0 hC0).symm)
end ReciprocityTheory.ChartRestriction.G.Geo
