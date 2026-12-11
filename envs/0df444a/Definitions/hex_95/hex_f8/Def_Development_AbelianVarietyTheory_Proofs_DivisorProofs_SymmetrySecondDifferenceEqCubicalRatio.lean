-- Prove2me | Definitions.hex_95.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySecondDifferenceEqCubicalRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySecondDifferenceEqCubicalRatio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:14:37.317496+00:00
-- url     : https://prove2.me/theorems/95f89bba-bb2e-5bf2-b035-36fd9796e9a5
-- title:
--   Symmetry Second Difference Eq Cubical Ratio
-- statement:
--   Definitions and structural lemmas for Symmetry Second Difference Eq Cubical Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetrySecondDifferenceEqCubicalRatio.lean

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
namespace GlobalTheory.PolDeg.SymCube
open GlobalTheory.UU
end GlobalTheory.PolDeg.SymCube


