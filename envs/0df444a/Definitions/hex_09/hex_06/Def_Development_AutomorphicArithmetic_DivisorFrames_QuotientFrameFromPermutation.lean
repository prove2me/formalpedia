-- Prove2me | Definitions.hex_09.hex_06.Def_Development_AutomorphicArithmetic_DivisorFrames_QuotientFrameFromPermutation
-- name    : Development_AutomorphicArithmetic_DivisorFrames_QuotientFrameFromPermutation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:44.530678+00:00
-- url     : https://prove2.me/theorems/0906ebe4-454f-56e8-95ae-a7e5ca2ea92b
-- title:
--   Quotient Frame From Permutation
-- statement:
--   Definitions and structural lemmas for Quotient Frame From Permutation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/QuotientFrameFromPermutation.lean

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)


