-- Prove2me | Definitions.hex_0e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T08:38:59.88925+00:00
-- url     : https://prove2.me/theorems/0e8d07fb-f2c8-5010-b8de-241beb16c1ee
-- title:
--   Picard Class Eq Zero Of Zero Dense Open And Section Open
-- statement:
--   Definitions and structural lemmas for Picard Class Eq Zero Of Zero Dense Open And Section Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardClassEqZeroOfZeroDenseOpenAndSectionOpen.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_fd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTwoOpenCoverUnitsSplitStatement
import Definitions.hex_92.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAboveDenseOpenEqGlobalMulPullbackStatement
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
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


