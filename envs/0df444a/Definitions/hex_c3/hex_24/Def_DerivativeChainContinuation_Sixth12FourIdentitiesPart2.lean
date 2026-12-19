-- Prove2me | Definitions.hex_c3.hex_24.Def_DerivativeChainContinuation_Sixth12FourIdentitiesPart2
-- name    : DerivativeChainContinuation_Sixth12FourIdentitiesPart2
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:07:42.643728+00:00
-- url     : https://prove2.me/theorems/c324fe31-5c7c-404c-aa18-861e40d7865d
-- title:
--   Sixth12FourIdentities exact identity 2
-- statement:
--   Exact polynomial identity 2 from Sixth12FourIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 14-18, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 20-24, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 26-30, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 32-36, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 8-12, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Four_identity_2 (t : ℂ) : sixth12FourQ t*(sixth12G2 t+3*sixth12G3 t*sixth12FourP t+6*sixth12G4 t*(sixth12FourP t)^2)=-sixth12FourC2 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12FourP,sixth12FourPCoeffs,sixth12FourQ,sixth12FourQCoeffs,sixth12FourC2,sixth12FourC2Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


