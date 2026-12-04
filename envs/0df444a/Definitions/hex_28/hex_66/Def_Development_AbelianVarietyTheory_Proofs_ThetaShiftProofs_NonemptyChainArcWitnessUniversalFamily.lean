-- Prove2me | Definitions.hex_28.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamily
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyChainArcWitnessUniversalFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:26.657331+00:00
-- url     : https://prove2.me/theorems/28668d5c-abd9-5777-b0ae-a3fa2090def0
-- title:
--   Nonempty Chain Arc Witness Universal Family
-- statement:
--   Definitions and structural lemmas for Nonempty Chain Arc Witness Universal Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyChainArcWitnessUniversalFamily.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_83.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyConstPts
import Definitions.hex_8d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GenericPointsConstantPointsFormalSumValuesStatement
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRigidifiedIsoAgreeAbelianFibresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
end GlobalTheory.ArcPts


