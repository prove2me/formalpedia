-- Prove2me | Definitions.hex_c5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:47:18.75047+00:00
-- url     : https://prove2.me/theorems/c5d27550-ce08-5d6c-b08c-627954b877a3
-- title:
--   Rigid Boundary Charts For Fan Of Unitary Separation
-- statement:
--   Definitions and structural lemmas for Rigid Boundary Charts For Fan Of Unitary Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidBoundaryChartsForFanOfUnitarySeparation.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartsOfUpre
import Definitions.hex_e4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationIsModelOfChartsStatement
import Definitions.hex_44.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleChartUnitaryBoundaryPointStatement
import Definitions.hex_85.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationSmoothSncBoundaryStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UChartJoin
end GlobalTheory.UChartJoin


