-- Prove2me | Definitions.hex_9c.hex_61.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart3
-- name    : DerivativeChainContinuation_Sixth12ThreeIdentitiesPart3
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:06:38.572611+00:00
-- url     : https://prove2.me/theorems/9c618aec-b657-4d9f-a1e6-84f40e712b26
-- title:
--   Sixth12ThreeIdentities exact identity 3
-- statement:
--   Exact polynomial identity 3 from Sixth12ThreeIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 14-18, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 20-24, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 26-30, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 32-36, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 8-12, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Three_identity_3 (t : ℂ) : sixth12ThreeQ t*(sixth12G3 t+4*sixth12G4 t*sixth12ThreeP t)=-sixth12ThreeC3 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeP,sixth12ThreePCoeffs,sixth12ThreeQ,sixth12ThreeQCoeffs,sixth12ThreeC3,sixth12ThreeC3Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


