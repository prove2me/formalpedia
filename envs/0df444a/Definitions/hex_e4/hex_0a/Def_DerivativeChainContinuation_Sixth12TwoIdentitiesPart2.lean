-- Prove2me | Definitions.hex_e4.hex_0a.Def_DerivativeChainContinuation_Sixth12TwoIdentitiesPart2
-- name    : DerivativeChainContinuation_Sixth12TwoIdentitiesPart2
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:07:15.377264+00:00
-- url     : https://prove2.me/theorems/e40a4ae4-1c7b-47cc-99ab-f563bcf1263c
-- title:
--   Sixth12TwoIdentities exact identity 2
-- statement:
--   Exact polynomial identity 2 from Sixth12TwoIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 14-18, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 20-24, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 26-30, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 32-36, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 8-12, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Two_identity_2 (t : ℂ) : sixth12TwoQ t*(sixth12G2 t+3*sixth12G3 t*sixth12TwoP t+6*sixth12G4 t*(sixth12TwoP t)^2)=-sixth12TwoC2 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoP,sixth12TwoPCoeffs,sixth12TwoQ,sixth12TwoQCoeffs,sixth12TwoC2,sixth12TwoC2Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


