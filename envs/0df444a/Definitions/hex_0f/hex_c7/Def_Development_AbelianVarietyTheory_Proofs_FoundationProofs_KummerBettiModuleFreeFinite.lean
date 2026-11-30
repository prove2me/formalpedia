-- Prove2me | Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:53:08.059489+00:00
-- url     : https://prove2.me/theorems/0fc7bb25-1925-4b8a-9188-407c15dada47
-- title:
--   Kummer Betti Module Free Finite
-- statement:
--   Definitions and structural lemmas for Kummer Betti Module Free Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerBettiModuleFreeFinite.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsionStatement
import Definitions.hex_f5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAddStatement
import Definitions.hex_e0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicSmulStatement
import Definitions.hex_6a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZeroStatement
import Definitions.hex_7c.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaOneGammaZeroHomogeneousCocyclesFiniteStatement
import Definitions.hex_64.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBettiCocycleKummerRelationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
namespace GlobalTheory.KZ
end GlobalTheory.KZ


