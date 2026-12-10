-- Prove2me | Definitions.hex_b6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardExtendOfLocallyTrivialNormalCodimTwoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardExtendOfLocallyTrivialNormalCodimTwoStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T04:59:17.423332+00:00
-- url     : https://prove2.me/theorems/b6ee7bf7-cb2c-55a9-9188-000a746b5536
-- title:
--   Cech Picard Extend Of Locally Trivial Normal Codim Two Statement
-- statement:
--   Definitions and structural lemmas for Cech Picard Extend Of Locally Trivial Normal Codim Two Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardExtendOfLocallyTrivialNormalCodimTwoStatement.lean

import Mathlib
import Definitions.hex_8d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardExtendOfLocallyTrivialNormalCodimTwo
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


