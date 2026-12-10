-- Prove2me | Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialAdditiveFamilyKilledByIsogeny
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialAdditiveFamilyKilledByIsogeny
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T15:51:11.326652+00:00
-- url     : https://prove2.me/theorems/cce64ac3-d486-5f7e-a814-5aac79e83181
-- title:
--   Exists Nontrivial Additive Family Killed By Isogeny
-- statement:
--   Definitions and structural lemmas for Exists Nontrivial Additive Family Killed By Isogeny, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNontrivialAdditiveFamilyKilledByIsogeny.lean

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialCharacterFiniteCommGroupStatement
import Definitions.hex_86.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedLineBundleEquivariantGeneratorStatement
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTrivialPullbackOfIsPullbackGeneratorStatement
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterEqOneOfDescendedLineBundleTrivialStatement
import Definitions.hex_e6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLineBundleAdditiveOfEquivariantGeneratoStatement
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
open GlobalTheory.CharKer
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CharKer
end GlobalTheory.CharKer


