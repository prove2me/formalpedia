-- Prove2me | Definitions.hex_fd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTwoOpenCoverUnitsSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTwoOpenCoverUnitsSplitStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:16:48.489848+00:00
-- url     : https://prove2.me/theorems/fd92cae0-4a2a-50a4-a2a6-74f78e8c1c08
-- title:
--   Cech Picard Eq Zero Of Two Open Cover Units Split Statement
-- statement:
--   Definitions and structural lemmas for Cech Picard Eq Zero Of Two Open Cover Units Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardEqZeroOfTwoOpenCoverUnitsSplitStatement.lean

import Mathlib
import Definitions.hex_5c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTwoOpenCoverUnitsSplit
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


