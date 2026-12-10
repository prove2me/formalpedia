-- Prove2me | Definitions.hex_61.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T14:43:21.494635+00:00
-- url     : https://prove2.me/theorems/610649eb-86b7-5d2c-a900-1e7907a7f8d4
-- title:
--   Omega Injective Saturation
-- statement:
--   Definitions and structural lemmas for Omega Injective Saturation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaInjectiveSaturation.lean

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_3f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparisonStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory
namespace PDivGroup
end PDivGroup
end GlobalTheory


