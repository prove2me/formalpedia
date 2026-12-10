-- Prove2me | Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOfIsOpenImmersionCompSurjecStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOfIsOpenImmersionCompSurjecStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:25:41.734813+00:00
-- url     : https://prove2.me/theorems/447fa932-1600-54b3-b5a4-e02639557ce0
-- title:
--   Geometrically Integral Of Is Open Immersion Comp Surjec Statement
-- statement:
--   Definitions and structural lemmas for Geometrically Integral Of Is Open Immersion Comp Surjec Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricallyIntegralOfIsOpenImmersionCompSurjecStatement.lean

import Mathlib
import Definitions.hex_59.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIntegralOfIsOpenImmersionCompSurjec
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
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


