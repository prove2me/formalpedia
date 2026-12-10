-- Prove2me | Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLineBundleAdditiveOfEquivariantGenerato
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLineBundleAdditiveOfEquivariantGenerato
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T10:26:31.039015+00:00
-- url     : https://prove2.me/theorems/1b78c4e7-42ee-5449-bcab-64eb0f3e30c9
-- title:
--   Character Line Bundle Additive Of Equivariant Generato
-- statement:
--   Definitions and structural lemmas for Character Line Bundle Additive Of Equivariant Generato, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLineBundleAdditiveOfEquivariantGenerato.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMapPairTimesIdentitySnd
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOfInvariantPullbackGeneratorStatement
import Definitions.hex_92.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackLineBundleGeneratorAdditivityDefectStatement
import Definitions.hex_76.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivityDefectGeneratorInvariantSameImageStatement
import Definitions.hex_c5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMapPairTimesIdentityFlatSurjectiveAffineStatement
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
namespace GlobalTheory.CharKer
end GlobalTheory.CharKer


