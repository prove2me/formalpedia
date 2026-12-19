-- Prove2me | Definitions.hex_62.hex_5e.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart1
-- name    : DerivativeChainContinuation_Sixth12OneIdentitiesPart1
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:06:34.779685+00:00
-- url     : https://prove2.me/theorems/625e1670-22de-4d9e-845f-7b6c2bac455f
-- title:
--   Sixth12OneIdentities exact identity 1
-- statement:
--   Exact polynomial identity 1 from Sixth12OneIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 14-18, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 20-24, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 26-30, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 32-36, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 8-12, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12One_identity_1 (t : ℂ) : sixth12OneQ t*(sixth12G1 t+2*sixth12G2 t*sixth12OneP t+3*sixth12G3 t*(sixth12OneP t)^2+4*sixth12G4 t*(sixth12OneP t)^3)=1-sixth12OneC1 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12OneP,sixth12OnePCoeffs,sixth12OneQ,sixth12OneQCoeffs,sixth12OneC1,sixth12OneC1Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


