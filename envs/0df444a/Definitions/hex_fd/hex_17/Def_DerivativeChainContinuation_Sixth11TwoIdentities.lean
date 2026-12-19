-- Prove2me | Definitions.hex_fd.hex_17.Def_DerivativeChainContinuation_Sixth11TwoIdentities
-- name    : DerivativeChainContinuation_Sixth11TwoIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:53:50.701064+00:00
-- url     : https://prove2.me/theorems/fd17b097-e5be-49f0-9083-89ee94ddf22e
-- title:
--   Sixth11Two Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11Two_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11TwoQ t *
--         DerivativeChainContinuation.sixth11G t (DerivativeChainContinuation.sixth11TwoP t) =
--       -DerivativeChainContinuation.sixth11TwoC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11TwoQ t *
--         (DerivativeChainContinuation.sixth11G1 t +
--             2 * DerivativeChainContinuation.sixth11G2 t * DerivativeChainContinuation.sixth11TwoP t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11TwoP t ^ 2) =
--       1 - DerivativeChainContinuation.sixth11TwoC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11TwoQ t *
--         (DerivativeChainContinuation.sixth11G2 t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11TwoP t) =
--       -DerivativeChainContinuation.sixth11TwoC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Two_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11TwoQ t * DerivativeChainContinuation.sixth11G3 t =
--       -DerivativeChainContinuation.sixth11TwoC3 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoIdentities.lean, lines 13-16, SHA-256 b2e9933e5db65e687351750304fb20567724792029a36df250d5b5fec5dcd72a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoIdentities.lean, lines 18-21, SHA-256 b2e9933e5db65e687351750304fb20567724792029a36df250d5b5fec5dcd72a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoIdentities.lean, lines 23-26, SHA-256 b2e9933e5db65e687351750304fb20567724792029a36df250d5b5fec5dcd72a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11TwoIdentities.lean, lines 8-11, SHA-256 b2e9933e5db65e687351750304fb20567724792029a36df250d5b5fec5dcd72a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth11Two_identity_0 (t : ℂ) : sixth11TwoQ t*sixth11G t (sixth11TwoP t)=-sixth11TwoC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11TwoP,sixth11TwoPCoeffs,sixth11TwoQ,sixth11TwoQCoeffs,sixth11TwoC0,sixth11TwoC0Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Two_identity_1 (t : ℂ) : sixth11TwoQ t*(sixth11G1 t+2*sixth11G2 t*sixth11TwoP t+3*sixth11G3 t*(sixth11TwoP t)^2)=1-sixth11TwoC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11TwoP,sixth11TwoPCoeffs,sixth11TwoQ,sixth11TwoQCoeffs,sixth11TwoC1,sixth11TwoC1Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Two_identity_2 (t : ℂ) : sixth11TwoQ t*(sixth11G2 t+3*sixth11G3 t*sixth11TwoP t)=-sixth11TwoC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11TwoP,sixth11TwoPCoeffs,sixth11TwoQ,sixth11TwoQCoeffs,sixth11TwoC2,sixth11TwoC2Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Two_identity_3 (t : ℂ) : sixth11TwoQ t*sixth11G3 t=-sixth11TwoC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11TwoP,sixth11TwoPCoeffs,sixth11TwoQ,sixth11TwoQCoeffs,sixth11TwoC3,sixth11TwoC3Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


