-- Prove2me | Definitions.hex_3c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauPeriodValNegCubicalRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauPeriodValNegCubicalRatio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:19:34.259944+00:00
-- url     : https://prove2.me/theorems/3ce15070-b88d-567f-b203-01b9069bdee6
-- title:
--   Tau Period Val Neg Cubical Ratio
-- statement:
--   Definitions and structural lemmas for Tau Period Val Neg Cubical Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauPeriodValNegCubicalRatio.lean

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TauNeg
end GlobalTheory.TauNeg


