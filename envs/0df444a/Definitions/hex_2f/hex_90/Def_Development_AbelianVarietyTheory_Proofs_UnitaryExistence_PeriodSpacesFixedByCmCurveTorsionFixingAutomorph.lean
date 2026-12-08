-- Prove2me | Definitions.hex_2f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorph
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodSpacesFixedByCmCurveTorsionFixingAutomorph
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:54:36.000316+00:00
-- url     : https://prove2.me/theorems/2f9070fb-48c1-5d8f-b9a7-c2ce08d78d2c
-- title:
--   Period Spaces Fixed By Cm Curve Torsion Fixing Automorph
-- statement:
--   Definitions and structural lemmas for Period Spaces Fixed By Cm Curve Torsion Fixing Automorph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/PeriodSpacesFixedByCmCurveTorsionFixingAutomorph.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PermutesPeriodSpacesIdOfFixesCmCurveTorsion
import Definitions.hex_e4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexLinearOfPureTypes
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingAtConjugateSplitPointTransportedTwistedStatement
import Definitions.hex_03.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodSpacePermOfComplexAutStatement
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPeriodAnyLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompRat.AnyLevel
end GlobalTheory.CompRat.AnyLevel


