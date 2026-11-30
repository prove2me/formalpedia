-- Prove2me | Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:22:18.560102+00:00
-- url     : https://prove2.me/theorems/e5d9b166-c3f0-59e9-acda-d6ab3a827f69
-- title:
--   Interlaced Signed Parameters
-- statement:
--   Definitions and structural lemmas for Interlaced Signed Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InterlacedSignedParameters.lean

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
namespace GlobalTheory.SignedHC.GridData
def mergedDecreasingWordPiZeroDZero (G : GridData) (p : ℕ) : ℚ :=
  if p ≤ G.m then G.a p
  else if p ≤ G.m + 2 * (G.k - 1) then
    (if (p - G.m) % 2 = 1 then (G.v ((p - G.m + 3) / 2) : ℚ) else G.vHalf ((p - G.m + 2) / 2))
  else -(G.b (p - G.m - 2 * (G.k - 1)) : ℚ)
def mergedDecreasingWordParity (G : GridData) (p : ℕ) : Bool := decide ((G.m + p) % 2 = 1)
end GlobalTheory.SignedHC.GridData
namespace GlobalTheory.SignedHC.GridData
end GlobalTheory.SignedHC.GridData


