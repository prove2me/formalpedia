-- Prove2me | Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationValueSpacesGenericPointDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationValueSpacesGenericPointDictionary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:23:25.6581+00:00
-- url     : https://prove2.me/theorems/f73bdc04-b413-5bff-acd0-6f6fc094ec05
-- title:
--   Polarisation Value Spaces Generic Point Dictionary
-- statement:
--   Definitions and structural lemmas for Polarisation Value Spaces Generic Point Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisationValueSpacesGenericPointDictionary.lean

import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
import Definitions.hex_a4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionValueInFrameLocalRingPoint
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegreeFormsDimensionGenericFibreLe
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerThroughGeneratingLineBundleIsoStatement
import Definitions.hex_7c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerThroughGenIsoAndSchemeIsoStatement
import Definitions.hex_74.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueRelationSectionsThroughGeneratingIsoStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueOfSectionPullbackScalarMultipleStatement
import Definitions.hex_97.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackPowerBundleScalarOneStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueSectionInChartOfFrameValueStatement
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerMulGlobalFunctionStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatSym
end GlobalTheory.HeatSym


