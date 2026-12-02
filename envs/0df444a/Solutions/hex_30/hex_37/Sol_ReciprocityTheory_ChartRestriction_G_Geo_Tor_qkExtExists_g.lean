-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:08:47.408679+00:00
-- url     : https://prove2.me/submissions/6f58f457-3224-4bf6-b0bb-5367e7b39282

import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_72.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsG
import Theorems.hex_46.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkExtExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
theorem solution : QkExtExistsSt := by
  first
  | exact ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists
  | (intros; exact ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists)
  | (apply ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists <;> first | assumption | infer_instance)
