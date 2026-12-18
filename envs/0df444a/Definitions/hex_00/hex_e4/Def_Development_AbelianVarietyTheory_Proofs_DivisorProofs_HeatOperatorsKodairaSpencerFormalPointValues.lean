-- Prove2me | Definitions.hex_00.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorsKodairaSpencerFormalPointValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorsKodairaSpencerFormalPointValues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:27:11.705992+00:00
-- url     : https://prove2.me/theorems/00e41fd3-245a-5582-ba60-473c5098401f
-- title:
--   Heat Operators Kodaira Spencer Formal Point Values
-- statement:
--   Definitions and structural lemmas for Heat Operators Kodaira Spencer Formal Point Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorsKodairaSpencerFormalPointValues.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_33.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocusStatement
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstantStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeatOperatorValuesRingOperatorFractionFieldStatement
import Definitions.hex_a0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionFieldMapBasicOpenFormalPointStatement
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
namespace GlobalTheory.HeatV
end GlobalTheory.HeatV


