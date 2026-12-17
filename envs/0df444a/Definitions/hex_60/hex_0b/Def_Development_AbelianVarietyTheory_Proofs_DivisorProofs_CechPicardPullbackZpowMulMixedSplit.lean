-- Prove2me | Definitions.hex_60.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowMulMixedSplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowMulMixedSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:37:53.841668+00:00
-- url     : https://prove2.me/theorems/600bc4c8-eb60-5195-98d6-ba19901e48e6
-- title:
--   Cech Picard Pullback Zpow Mul Mixed Split
-- statement:
--   Definitions and structural lemmas for Cech Picard Pullback Zpow Mul Mixed Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardPullbackZpowMulMixedSplit.lean

import Mathlib
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiMapFst
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_93.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPullOfRigOfSym
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CubeMixed
open GlobalTheory.CechPic
end GlobalTheory.CubeMixed


