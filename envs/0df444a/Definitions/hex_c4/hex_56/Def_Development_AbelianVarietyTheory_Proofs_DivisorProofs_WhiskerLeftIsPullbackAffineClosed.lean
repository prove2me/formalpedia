-- Prove2me | Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhiskerLeftIsPullbackAffineClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhiskerLeftIsPullbackAffineClosed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T08:36:43.645389+00:00
-- url     : https://prove2.me/theorems/c456f547-ae52-5ade-a5cc-2d0f5b653925
-- title:
--   Whisker Left Is Pullback Affine Closed
-- statement:
--   Definitions and structural lemmas for Whisker Left Is Pullback Affine Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhiskerLeftIsPullbackAffineClosed.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Glues
import Definitions.hex_44.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionWhiskerLeftRangePreimageSnd
import Definitions.hex_10.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareSectionsGlueOfBasisStatement
import Definitions.hex_11.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchedFunctionsGlueAffineFlatBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PinchLift
end GlobalTheory.PinchLift


