-- Prove2me | Definitions.hex_b0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:00:44.051084+00:00
-- url     : https://prove2.me/theorems/b0fab827-e43b-5a8c-80fe-e65b4afa2941
-- title:
--   Induced Det Twist Pair Character
-- statement:
--   Definitions and structural lemmas for Induced Det Twist Pair Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
namespace GlobalTheory.IndJacBlock.Fwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndJacBlock.Fwd
namespace GlobalTheory.IndJacBlock
end GlobalTheory.IndJacBlock


