-- Prove2me | Definitions.hex_c2.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_CokernelFrameCompatMono
-- name    : Development_AutomorphicArithmetic_DivisorFrames_CokernelFrameCompatMono
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:14:40.718426+00:00
-- url     : https://prove2.me/theorems/c29dfe57-17ef-50a4-a3e6-2cab42b6d4f3
-- title:
--   Cokernel Frame Compat Mono
-- statement:
--   Definitions and structural lemmas for Cokernel Frame Compat Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CokernelFrameCompatMono.lean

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


