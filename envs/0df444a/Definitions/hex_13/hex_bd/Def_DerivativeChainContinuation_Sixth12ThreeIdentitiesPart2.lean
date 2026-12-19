-- Prove2me | Definitions.hex_13.hex_bd.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart2
-- name    : DerivativeChainContinuation_Sixth12ThreeIdentitiesPart2
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:06:58.949276+00:00
-- url     : https://prove2.me/theorems/13bd427c-68f7-4d40-bec3-37d02088e5c1
-- title:
--   Sixth12ThreeIdentities exact identity 2
-- statement:
--   Exact polynomial identity 2 from Sixth12ThreeIdentities. The formal statement and proof are copied byte-for-byte from the frozen source command; coefficient data remain exact.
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

theorem sixth12Three_identity_2 (t : ℂ) : sixth12ThreeQ t*(sixth12G2 t+3*sixth12G3 t*sixth12ThreeP t+6*sixth12G4 t*(sixth12ThreeP t)^2)=-sixth12ThreeC2 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeP,sixth12ThreePCoeffs,sixth12ThreeQ,sixth12ThreeQCoeffs,sixth12ThreeC2,sixth12ThreeC2Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


