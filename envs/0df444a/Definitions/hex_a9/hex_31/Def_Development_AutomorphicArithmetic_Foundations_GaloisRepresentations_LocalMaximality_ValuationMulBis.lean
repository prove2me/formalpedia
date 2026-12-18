-- Prove2me | Definitions.hex_a9.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ValuationMulBis
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ValuationMulBis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:49:57.817379+00:00
-- url     : https://prove2.me/theorems/a931a5fc-4b61-51a3-a416-780ef2bfcfeb
-- title:
--   Valuation Mul Bis
-- statement:
--   Definitions and structural lemmas for Valuation Mul Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ValuationMulBis.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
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


