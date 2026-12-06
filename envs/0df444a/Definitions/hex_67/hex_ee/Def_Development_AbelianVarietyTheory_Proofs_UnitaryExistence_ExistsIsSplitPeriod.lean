-- Prove2me | Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:04:02.192537+00:00
-- url     : https://prove2.me/theorems/67eeb4b2-8756-58c1-9588-3a813d4b308e
-- title:
--   Exists Is Split Period
-- statement:
--   Definitions and structural lemmas for Exists Is Split Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIsSplitPeriod.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_be.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefiniteStatement
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefiniteStatement
import Definitions.hex_d7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplitStatement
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
namespace GlobalTheory.CompRat
end GlobalTheory.CompRat


