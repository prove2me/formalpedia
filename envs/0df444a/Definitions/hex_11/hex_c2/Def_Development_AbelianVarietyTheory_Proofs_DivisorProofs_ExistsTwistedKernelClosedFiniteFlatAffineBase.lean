-- Prove2me | Definitions.hex_11.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedKernelClosedFiniteFlatAffineBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedKernelClosedFiniteFlatAffineBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:12:52.589483+00:00
-- url     : https://prove2.me/theorems/11c292e4-a171-5fdc-bc40-36101f5efd23
-- title:
--   Exists Twisted Kernel Closed Finite Flat Affine Base
-- statement:
--   Definitions and structural lemmas for Exists Twisted Kernel Closed Finite Flat Affine Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedKernelClosedFiniteFlatAffineBase.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffine
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelFiniteFlatSurjectiveOverBaseStatement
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


