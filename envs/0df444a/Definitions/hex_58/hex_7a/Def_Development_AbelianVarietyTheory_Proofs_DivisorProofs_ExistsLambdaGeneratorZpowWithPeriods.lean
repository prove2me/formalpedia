-- Prove2me | Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLambdaGeneratorZpowWithPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLambdaGeneratorZpowWithPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:53:28.113355+00:00
-- url     : https://prove2.me/theorems/587aafe3-367d-5b2d-88ab-81c10e4d1e12
-- title:
--   Exists Lambda Generator Zpow With Periods
-- statement:
--   Definitions and structural lemmas for Exists Lambda Generator Zpow With Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLambdaGeneratorZpowWithPeriods.lean

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_f9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorNontrivial
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
open GlobalTheory.TauTwist ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
end GlobalTheory.Mum


