-- Prove2me | Definitions.hex_7b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFamilyOfPullbackFiniteSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFamilyOfPullbackFiniteSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:00:10.765116+00:00
-- url     : https://prove2.me/theorems/7b66f479-cb40-5750-9ce0-a3c3a11bce89
-- title:
--   Exists Additive Family Of Pullback Finite Surjective
-- statement:
--   Definitions and structural lemmas for Exists Additive Family Of Pullback Finite Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdditiveFamilyOfPullbackFiniteSurjective.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveLineBundleFamilyOfGeometricFibresStatement
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Pinch
end GlobalTheory.Pinch


