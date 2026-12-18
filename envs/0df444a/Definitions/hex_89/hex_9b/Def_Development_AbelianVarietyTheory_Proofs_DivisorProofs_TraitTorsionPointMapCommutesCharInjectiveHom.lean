-- Prove2me | Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitTorsionPointMapCommutesCharInjectiveHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitTorsionPointMapCommutesCharInjectiveHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:33.025147+00:00
-- url     : https://prove2.me/theorems/899b8c44-5412-5b71-9c23-c8126c262585
-- title:
--   Trait Torsion Point Map Commutes Char Injective Hom
-- statement:
--   Definitions and structural lemmas for Trait Torsion Point Map Commutes Char Injective Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitTorsionPointMapCommutesCharInjectiveHom.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointEndomorphismImageEqMovedGtPoint
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharactersStatement
import Definitions.hex_5c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedConvolutionCancelInjectiveLatticeHomStatement
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionCrossRelationIffOfThetaActionStatement
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrossRelationSectionsAmpleSourcePowerStatement
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.Mum.Two.KeyDvr
open GlobalTheory.TorusExt GlobalTheory.UT.CoefBasic GlobalTheory.UT.EndTors
attribute [local instance] gtGroup
end GlobalTheory.Mum.Two.KeyDvr


