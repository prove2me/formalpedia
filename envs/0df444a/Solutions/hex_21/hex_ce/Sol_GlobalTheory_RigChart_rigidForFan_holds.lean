-- Prove2me | solution 1 for GlobalTheory.RigChart.rigidForFan_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T12:12:25.697101+00:00
-- url     : https://prove2.me/submissions/15b23a88-64aa-458e-a391-b88e088dce3e

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_b6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparationStatement
import Definitions.hex_78.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBaseStatement
import Definitions.hex_ed.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanUnitaryDatum
import Theorems.hex_31.hex_ac.Thm_GlobalTheory_T_rigidBoundaryChartsForFan_of_unitarySeparation
import Theorems.hex_e2.hex_80.Thm_GlobalTheory_T_unitaryToroidalSeparation_of_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigChart
namespace GlobalTheory.RigChart
theorem _root_.solution : GlobalTheory.RigChart.RigidForFan :=
  GlobalTheory.T.rigidBoundaryChartsForFan_of_unitarySeparation GlobalTheory.T.unitaryToroidalSeparation_of_base
end GlobalTheory.RigChart
