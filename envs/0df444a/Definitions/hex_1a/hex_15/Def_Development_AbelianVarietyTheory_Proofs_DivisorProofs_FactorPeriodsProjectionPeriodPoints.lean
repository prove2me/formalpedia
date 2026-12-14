-- Prove2me | Definitions.hex_1a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPeriodsProjectionPeriodPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPeriodsProjectionPeriodPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:41:00.336374+00:00
-- url     : https://prove2.me/theorems/1a158804-ba5e-5783-b3ff-ac4bf45f2930
-- title:
--   Factor Periods Projection Period Points
-- statement:
--   Definitions and structural lemmas for Factor Periods Projection Period Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPeriodsProjectionPeriodPoints.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointActionPeriodValueFractionFielStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueOneZeroFirstFactorStatement
import Definitions.hex_13.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoTwoHomNormalisedAtOriginStatement
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoValueOneZeroFirstFactorStatement
import Definitions.hex_c2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoEqRosatiGeneratorMulComparisonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section


