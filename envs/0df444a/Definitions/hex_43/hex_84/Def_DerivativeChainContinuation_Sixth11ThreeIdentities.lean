-- Prove2me | Definitions.hex_43.hex_84.Def_DerivativeChainContinuation_Sixth11ThreeIdentities
-- name    : DerivativeChainContinuation_Sixth11ThreeIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:54:27.886563+00:00
-- url     : https://prove2.me/theorems/4384198f-1103-4394-b6a2-237d41589119
-- title:
--   Sixth11Three Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11Three_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11ThreeQ t *
--         DerivativeChainContinuation.sixth11G t (DerivativeChainContinuation.sixth11ThreeP t) =
--       -DerivativeChainContinuation.sixth11ThreeC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11ThreeQ t *
--         (DerivativeChainContinuation.sixth11G1 t +
--             2 * DerivativeChainContinuation.sixth11G2 t * DerivativeChainContinuation.sixth11ThreeP t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11ThreeP t ^ 2) =
--       1 - DerivativeChainContinuation.sixth11ThreeC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11ThreeQ t *
--         (DerivativeChainContinuation.sixth11G2 t +
--           3 * DerivativeChainContinuation.sixth11G3 t * DerivativeChainContinuation.sixth11ThreeP t) =
--       -DerivativeChainContinuation.sixth11ThreeC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Three_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth11ThreeQ t * DerivativeChainContinuation.sixth11G3 t =
--       -DerivativeChainContinuation.sixth11ThreeC3 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeIdentities.lean, lines 13-16, SHA-256 66235127464f97604dfe1e5419af27833257722109a33de4f9c94366e566c785. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeIdentities.lean, lines 18-21, SHA-256 66235127464f97604dfe1e5419af27833257722109a33de4f9c94366e566c785. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeIdentities.lean, lines 23-26, SHA-256 66235127464f97604dfe1e5419af27833257722109a33de4f9c94366e566c785. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11ThreeIdentities.lean, lines 8-11, SHA-256 66235127464f97604dfe1e5419af27833257722109a33de4f9c94366e566c785. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth11Three_identity_0 (t : ℂ) : sixth11ThreeQ t*sixth11G t (sixth11ThreeP t)=-sixth11ThreeC0 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11ThreeP,sixth11ThreePCoeffs,sixth11ThreeQ,sixth11ThreeQCoeffs,sixth11ThreeC0,sixth11ThreeC0Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Three_identity_1 (t : ℂ) : sixth11ThreeQ t*(sixth11G1 t+2*sixth11G2 t*sixth11ThreeP t+3*sixth11G3 t*(sixth11ThreeP t)^2)=1-sixth11ThreeC1 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11ThreeP,sixth11ThreePCoeffs,sixth11ThreeQ,sixth11ThreeQCoeffs,sixth11ThreeC1,sixth11ThreeC1Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Three_identity_2 (t : ℂ) : sixth11ThreeQ t*(sixth11G2 t+3*sixth11G3 t*sixth11ThreeP t)=-sixth11ThreeC2 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11ThreeP,sixth11ThreePCoeffs,sixth11ThreeQ,sixth11ThreeQCoeffs,sixth11ThreeC2,sixth11ThreeC2Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring

theorem sixth11Three_identity_3 (t : ℂ) : sixth11ThreeQ t*sixth11G3 t=-sixth11ThreeC3 t := by
  norm_num (config := { maxSteps := 1000000 }) [sixth11ThreeP,sixth11ThreePCoeffs,sixth11ThreeQ,sixth11ThreeQCoeffs,sixth11ThreeC3,sixth11ThreeC3Coeffs,sixth11G,sixth11G0,sixth11G1,sixth11G2,sixth11G3,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


