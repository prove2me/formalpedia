-- Prove2me | Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardTwoNsmulPullbackEqZeroOnTripleParamete
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardTwoNsmulPullbackEqZeroOnTripleParamete
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:20:10.182752+00:00
-- url     : https://prove2.me/theorems/2e1e725d-8328-5940-92ad-4343f975570e
-- title:
--   Cech Picard Two Nsmul Pullback Eq Zero On Triple Paramete
-- statement:
--   Definitions and structural lemmas for Cech Picard Two Nsmul Pullback Eq Zero On Triple Paramete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardTwoNsmulPullbackEqZeroOnTripleParamete.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpenStatement
import Definitions.hex_a3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwicePicardClassEqZeroOfTranslatesMemOpenStatement
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


