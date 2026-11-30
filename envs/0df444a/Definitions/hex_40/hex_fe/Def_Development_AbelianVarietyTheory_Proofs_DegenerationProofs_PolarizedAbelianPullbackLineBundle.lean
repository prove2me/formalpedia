-- Prove2me | Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianPullbackLineBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianPullbackLineBundle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:40.020088+00:00
-- url     : https://prove2.me/theorems/40fe44b1-1e9e-5a8d-ac0e-05490db41a3e
-- title:
--   Polarized Abelian Pullback Line Bundle
-- statement:
--   Definitions and structural lemmas for Polarized Abelian Pullback Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PolarizedAbelianPullbackLineBundle.lean

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
namespace GlobalTheory.Ex.Trait
end GlobalTheory.Ex.Trait


