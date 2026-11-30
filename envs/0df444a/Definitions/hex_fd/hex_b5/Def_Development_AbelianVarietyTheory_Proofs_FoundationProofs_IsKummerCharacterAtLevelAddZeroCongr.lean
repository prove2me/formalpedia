-- Prove2me | Definitions.hex_fd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongr
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongr
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:14:59.104361+00:00
-- url     : https://prove2.me/theorems/fdb54ab1-c532-42d9-933f-84772eb9f55a
-- title:
--   Is Kummer Character At Level Add Zero Congr
-- statement:
--   Definitions and structural lemmas for Is Kummer Character At Level Add Zero Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsKummerCharacterAtLevelAddZeroCongr.lean

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_09.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowPropertiesStatement
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
namespace GlobalTheory.KZ.H3.KumAdd
instance neZero_pow (l n : ℕ) [Fact l.Prime] : NeZero (l ^ n) :=
  ⟨pow_ne_zero n (Fact.out : l.Prime).ne_zero⟩
end GlobalTheory.KZ.H3.KumAdd
namespace GlobalTheory.KZ.H3.KumAdd
end GlobalTheory.KZ.H3.KumAdd


