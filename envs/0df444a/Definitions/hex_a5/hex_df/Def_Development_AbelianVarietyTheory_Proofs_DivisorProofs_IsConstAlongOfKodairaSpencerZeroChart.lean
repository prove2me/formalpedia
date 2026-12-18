-- Prove2me | Definitions.hex_a5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstAlongOfKodairaSpencerZeroChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstAlongOfKodairaSpencerZeroChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:40:48.765471+00:00
-- url     : https://prove2.me/theorems/a5df606d-e422-5328-872a-842294a1f88e
-- title:
--   Is Const Along Of Kodaira Spencer Zero Chart
-- statement:
--   Definitions and structural lemmas for Is Const Along Of Kodaira Spencer Zero Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConstAlongOfKodairaSpencerZeroChart.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorCommutingPeriodsStatement
import Definitions.hex_10.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFieldsStatement
import Definitions.hex_9e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolMemMaximalIdealOfKodairaSpencerZeroStatement
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataConstantOfFlatHeatOperatorsStatement
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KSConst
end GlobalTheory.KSConst


