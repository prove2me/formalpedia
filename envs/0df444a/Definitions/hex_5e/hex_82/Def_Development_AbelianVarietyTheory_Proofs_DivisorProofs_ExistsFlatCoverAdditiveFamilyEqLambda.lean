-- Prove2me | Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverAdditiveFamilyEqLambda
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverAdditiveFamilyEqLambda
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:17.362617+00:00
-- url     : https://prove2.me/theorems/5e8228e2-b08f-5e70-8d82-0ff544817dce
-- title:
--   Exists Flat Cover Additive Family Eq Lambda
-- statement:
--   Definitions and structural lemmas for Exists Flat Cover Additive Family Eq Lambda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatCoverAdditiveFamilyEqLambda.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedKernelClosedFiniteFlatAffineBaseStatement
import Definitions.hex_04.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFamilyAgreementLocusOfAffineOpenStatement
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
namespace GlobalTheory.DualCover
end GlobalTheory.DualCover


