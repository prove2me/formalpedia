-- Prove2me | Definitions.hex_fb.hex_56.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart1
-- name    : DerivativeChainContinuation_Sixth12ThreeIdentitiesPart1
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:07:30.595677+00:00
-- url     : https://prove2.me/theorems/fb56f3ca-5376-4a26-b1c9-d033c6e2dd7c
-- title:
--   Sixth12ThreeIdentities exact identity 1
-- statement:
--   Exact polynomial identity 1 from Sixth12ThreeIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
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

theorem sixth12Three_identity_1 (t : ℂ) : sixth12ThreeQ t*(sixth12G1 t+2*sixth12G2 t*sixth12ThreeP t+3*sixth12G3 t*(sixth12ThreeP t)^2+4*sixth12G4 t*(sixth12ThreeP t)^3)=1-sixth12ThreeC1 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeP,sixth12ThreePCoeffs,sixth12ThreeQ,sixth12ThreeQCoeffs,sixth12ThreeC1,sixth12ThreeC1Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


