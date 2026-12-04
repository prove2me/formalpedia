-- Prove2me | Definitions.hex_b1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmpCongrOfExEq
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmpCongrOfExEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:42:57.473614+00:00
-- url     : https://prove2.me/theorems/b100bcd6-0821-580d-beb1-502312e29cd5
-- title:
--   Cmp Congr Of Ex Eq
-- statement:
--   Definitions and structural lemmas for Cmp Congr Of Ex Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmpCongrOfExEq.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_63.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FibreComparison
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FamilyUnifComponentConst
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpEqOfIsometryMatchingMarkingsStatement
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


