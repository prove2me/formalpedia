-- Prove2me | Definitions.hex_d8.hex_6b.Def_DerivativeChainContinuation_Sixth9FastTwoIdentities
-- name    : DerivativeChainContinuation_Sixth9FastTwoIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:40.368649+00:00
-- url     : https://prove2.me/theorems/d86b3b40-6775-4cd1-9a69-8d0326f5bf02
-- title:
--   Sixth9Fast Two Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastTwoQ t *
--         DerivativeChainContinuation.sixth9G t (DerivativeChainContinuation.sixth9FastTwoP t) =
--       -DerivativeChainContinuation.sixth9FastTwoC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastTwoQ t *
--         (DerivativeChainContinuation.sixth9G1 t +
--             2 * DerivativeChainContinuation.sixth9G2 t * DerivativeChainContinuation.sixth9FastTwoP t -
--           6 * DerivativeChainContinuation.sixth9FastTwoP t ^ 2) =
--       1 - DerivativeChainContinuation.sixth9FastTwoC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth9FastTwoQ t *
--         (DerivativeChainContinuation.sixth9G2 t - 6 * DerivativeChainContinuation.sixth9FastTwoP t) =
--       -DerivativeChainContinuation.sixth9FastTwoC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9FastTwo_identity_3 : ∀ (t : ℂ), -2 * DerivativeChainContinuation.sixth9FastTwoQ t = -DerivativeChainContinuation.sixth9FastTwoC3 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoIdentities.lean, lines 13-16, SHA-256 4ef2796ce057068901020db19a39baba6da0764f77de8299572c824e4d744dac. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoIdentities.lean, lines 18-21, SHA-256 4ef2796ce057068901020db19a39baba6da0764f77de8299572c824e4d744dac. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoIdentities.lean, lines 23-26, SHA-256 4ef2796ce057068901020db19a39baba6da0764f77de8299572c824e4d744dac. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9FastTwoIdentities.lean, lines 8-11, SHA-256 4ef2796ce057068901020db19a39baba6da0764f77de8299572c824e4d744dac. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth9FastTwo_identity_0 (t : ℂ) : sixth9FastTwoQ t*sixth9G t (sixth9FastTwoP t)=-sixth9FastTwoC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoP,sixth9FastTwoPCoeffs,sixth9FastTwoQ,sixth9FastTwoQCoeffs,sixth9FastTwoC0,sixth9FastTwoC0Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastTwo_identity_1 (t : ℂ) : sixth9FastTwoQ t*(sixth9G1 t+2*sixth9G2 t*sixth9FastTwoP t-6*(sixth9FastTwoP t)^2)=1-sixth9FastTwoC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoP,sixth9FastTwoPCoeffs,sixth9FastTwoQ,sixth9FastTwoQCoeffs,sixth9FastTwoC1,sixth9FastTwoC1Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastTwo_identity_2 (t : ℂ) : sixth9FastTwoQ t*(sixth9G2 t-6*sixth9FastTwoP t)=-sixth9FastTwoC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoP,sixth9FastTwoPCoeffs,sixth9FastTwoQ,sixth9FastTwoQCoeffs,sixth9FastTwoC2,sixth9FastTwoC2Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth9FastTwo_identity_3 (t : ℂ) : -2*sixth9FastTwoQ t=-sixth9FastTwoC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth9FastTwoP,sixth9FastTwoPCoeffs,sixth9FastTwoQ,sixth9FastTwoQCoeffs,sixth9FastTwoC3,sixth9FastTwoC3Coeffs,sixth9G,sixth9G0,sixth9G1,sixth9G2,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


