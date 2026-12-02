-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:30:45.632168+00:00
-- url     : https://prove2.me/submissions/a8ed312e-ca35-4040-8a1c-018286a4db01

import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
import Theorems.hex_1a.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_poincareLelong_of_resolution_atlas
import Theorems.hex_47.hex_22.Thm_ReciprocityTheory_AnForm_M_layerM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
theorem solution (hE : ResExistsStatement) (hB : ResBridgeStatement) (hPush : ResDivPushStatement) :
    ArithmeticPoincareLelongFormula := by
  first
  | exact (ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_atlas hE hB ((((((((((((((((((((((((((((((((((((ReciprocityTheory.AnForm.M.layerM).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1 (((((((((ReciprocityTheory.AnForm.M.layerM).2).2).2).2).2).2).2).2).1 hPush)
  | (intros; exact (ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_atlas hE hB ((((((((((((((((((((((((((((((((((((ReciprocityTheory.AnForm.M.layerM).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1 (((((((((ReciprocityTheory.AnForm.M.layerM).2).2).2).2).2).2).2).2).1 hPush))
  | (apply ReciprocityTheory.AnForm.M.layerM <;> first | assumption | infer_instance)
