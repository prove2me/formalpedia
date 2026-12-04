-- Prove2me | Definitions.hex_c7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransportedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransportedStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:21:45.934592+00:00
-- url     : https://prove2.me/theorems/c7d732ed-d5a7-5ba3-a351-bd8005e5fb35
-- title:
--   Constant Tangent Eq Formal Point Transported Statement
-- statement:
--   Definitions and structural lemmas for Constant Tangent Eq Formal Point Transported Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantTangentEqFormalPointTransportedStatement.lean

import Mathlib
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan


