-- Prove2me | Definitions.hex_65.hex_51.Def_DerivativeChainContinuation_Sixth11OneIdentities
-- name    : DerivativeChainContinuation_Sixth11OneIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:38.302124+00:00
-- url     : https://prove2.me/theorems/65511ab9-151e-49cf-988e-231399578c10
-- title:
--   Sixth11One Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11One_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11OneQ t *
--         DerivativeChainContinuation.sixth11G t (DerivativeChainContinuation.sixth11OneP t) =
--       -DerivativeChainContinuation.sixth11OneC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11OneQ t *
--         (DerivativeChainContinuation.sixth11G1 t +
--             2 * DerivativeChainContinuation.sixth11G2 t * DerivativeChainContinuation.sixth11OneP t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11OneP t ^ 2) =
--       1 - DerivativeChainContinuation.sixth11OneC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11OneQ t *
--         (DerivativeChainContinuation.sixth11G2 t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11OneP t) =
--       -DerivativeChainContinuation.sixth11OneC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11One_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11OneQ t * DerivativeChainContinuation.sixth11G3 t =
--       -DerivativeChainContinuation.sixth11OneC3 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneIdentities.lean, lines 13-16, SHA-256 e3a4007c1f968afe28dfa80d23179d6a7dc3a4e99c4337a65c16427398deefde. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneIdentities.lean, lines 18-21, SHA-256 e3a4007c1f968afe28dfa80d23179d6a7dc3a4e99c4337a65c16427398deefde. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneIdentities.lean, lines 23-26, SHA-256 e3a4007c1f968afe28dfa80d23179d6a7dc3a4e99c4337a65c16427398deefde. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11OneIdentities.lean, lines 8-11, SHA-256 e3a4007c1f968afe28dfa80d23179d6a7dc3a4e99c4337a65c16427398deefde. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth11One_identity_0 (t : ℂ) : sixth11OneQ t*sixth11G t (sixth11OneP t)=-sixth11OneC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11OneP,sixth11OnePCoeffs,sixth11OneQ,sixth11OneQCoeffs,sixth11OneC0,sixth11OneC0Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11One_identity_1 (t : ℂ) : sixth11OneQ t*(sixth11G1 t+2*sixth11G2 t*sixth11OneP t+3*sixth11G3 t*(sixth11OneP t)^2)=1-sixth11OneC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11OneP,sixth11OnePCoeffs,sixth11OneQ,sixth11OneQCoeffs,sixth11OneC1,sixth11OneC1Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11One_identity_2 (t : ℂ) : sixth11OneQ t*(sixth11G2 t+3*sixth11G3 t*sixth11OneP t)=-sixth11OneC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11OneP,sixth11OnePCoeffs,sixth11OneQ,sixth11OneQCoeffs,sixth11OneC2,sixth11OneC2Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11One_identity_3 (t : ℂ) : sixth11OneQ t*sixth11G3 t=-sixth11OneC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11OneP,sixth11OnePCoeffs,sixth11OneQ,sixth11OneQCoeffs,sixth11OneC3,sixth11OneC3Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


