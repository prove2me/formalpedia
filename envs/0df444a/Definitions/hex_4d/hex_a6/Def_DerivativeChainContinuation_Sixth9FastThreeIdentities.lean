-- Prove2me | Definitions.hex_4d.hex_a6.Def_DerivativeChainContinuation_Sixth9FastThreeIdentities
-- name    : DerivativeChainContinuation_Sixth9FastThreeIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:46.80109+00:00
-- url     : https://prove2.me/theorems/4da68784-c90d-46f1-b138-bee81c0a915d
-- title:
--   Sixth9Fast Three Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastThreeQ t *
--         DerivativeChainContinuation.sixth9G t (DerivativeChainContinuation.sixth9FastThreeP t) =
--       -DerivativeChainContinuation.sixth9FastThreeC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastThreeQ t *
--         (DerivativeChainContinuation.sixth9G1 t +
--             2 * DerivativeChainContinuation.sixth9G2 t * DerivativeChainContinuation.sixth9FastThreeP t -
--           6 * DerivativeChainContinuation.sixth9FastThreeP t ^ 2) =
--       1 - DerivativeChainContinuation.sixth9FastThreeC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastThreeQ t *
--         (DerivativeChainContinuation.sixth9G2 t - 6 * DerivativeChainContinuation.sixth9FastThreeP t) =
--       -DerivativeChainContinuation.sixth9FastThreeC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastThree_identity_3 : ∀ (t : ℂ), -2 * DerivativeChainContinuation.sixth9FastThreeQ t = -DerivativeChainContinuation.sixth9FastThreeC3 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeIdentities.lean, lines 13-16, SHA-256 259e46b7aac7b7e0cf1d45d1a0b710cc4d730e59190f37c299234d776d6c4ab1. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeIdentities.lean, lines 18-21, SHA-256 259e46b7aac7b7e0cf1d45d1a0b710cc4d730e59190f37c299234d776d6c4ab1. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeIdentities.lean, lines 23-26, SHA-256 259e46b7aac7b7e0cf1d45d1a0b710cc4d730e59190f37c299234d776d6c4ab1. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastThreeIdentities.lean, lines 8-11, SHA-256 259e46b7aac7b7e0cf1d45d1a0b710cc4d730e59190f37c299234d776d6c4ab1. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth9FastThree_identity_0 (t : ℂ) : sixth9FastThreeQ t*sixth9G t (sixth9FastThreeP t)=-sixth9FastThreeC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeP,sixth9FastThreePCoeffs,sixth9FastThreeQ,sixth9FastThreeQCoeffs,sixth9FastThreeC0,sixth9FastThreeC0Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastThree_identity_1 (t : ℂ) : sixth9FastThreeQ t*(sixth9G1 t+2*sixth9G2 t*sixth9FastThreeP t-6*(sixth9FastThreeP t)^2)=1-sixth9FastThreeC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeP,sixth9FastThreePCoeffs,sixth9FastThreeQ,sixth9FastThreeQCoeffs,sixth9FastThreeC1,sixth9FastThreeC1Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastThree_identity_2 (t : ℂ) : sixth9FastThreeQ t*(sixth9G2 t-6*sixth9FastThreeP t)=-sixth9FastThreeC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeP,sixth9FastThreePCoeffs,sixth9FastThreeQ,sixth9FastThreeQCoeffs,sixth9FastThreeC2,sixth9FastThreeC2Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastThree_identity_3 (t : ℂ) : -2*sixth9FastThreeQ t=-sixth9FastThreeC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastThreeP,sixth9FastThreePCoeffs,sixth9FastThreeQ,sixth9FastThreeQCoeffs,sixth9FastThreeC3,sixth9FastThreeC3Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


