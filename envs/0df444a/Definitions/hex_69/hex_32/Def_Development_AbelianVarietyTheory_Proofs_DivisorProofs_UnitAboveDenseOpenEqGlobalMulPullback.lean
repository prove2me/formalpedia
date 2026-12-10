-- Prove2me | Definitions.hex_69.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAboveDenseOpenEqGlobalMulPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAboveDenseOpenEqGlobalMulPullback
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T05:04:16.281456+00:00
-- url     : https://prove2.me/theorems/69325fdc-8ab2-59c8-9265-5e7d00507e2f
-- title:
--   Unit Above Dense Open Eq Global Mul Pullback
-- statement:
--   Definitions and structural lemmas for Unit Above Dense Open Eq Global Mul Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAboveDenseOpenEqGlobalMulPullback.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueRigidifiedGeneratorExtendNormal
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.UnitAboveOpen
end GlobalTheory.UnitAboveOpen


