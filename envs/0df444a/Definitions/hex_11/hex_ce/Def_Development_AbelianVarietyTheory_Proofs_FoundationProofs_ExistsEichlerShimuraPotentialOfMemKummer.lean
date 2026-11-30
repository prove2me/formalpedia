-- Prove2me | Definitions.hex_11.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemKummer
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemKummer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:49.54848+00:00
-- url     : https://prove2.me/theorems/11cefc28-a046-52cc-8a03-2d1ced5bc69c
-- title:
--   Exists Eichler Shimura Potential Of Mem Kummer
-- statement:
--   Definitions and structural lemmas for Exists Eichler Shimura Potential Of Mem Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEichlerShimuraPotentialOfMemKummer.lean

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerPotentialRelationPadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ


