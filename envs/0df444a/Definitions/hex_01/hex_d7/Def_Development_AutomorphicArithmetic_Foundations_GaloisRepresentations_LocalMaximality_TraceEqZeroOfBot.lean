-- Prove2me | Definitions.hex_01.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceEqZeroOfBot
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceEqZeroOfBot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:54:34.429354+00:00
-- url     : https://prove2.me/theorems/01d75801-a057-5eda-b19d-a3704cc5607b
-- title:
--   Trace Eq Zero Of Bot
-- statement:
--   Definitions and structural lemmas for Trace Eq Zero Of Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TraceEqZeroOfBot.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogBasisAndVanishingAboveDimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


