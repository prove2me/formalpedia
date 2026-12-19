-- Prove2me | Definitions.hex_b1.hex_cc.Def_DerivativeChainContinuation_Sixth12FourIdentities
-- name    : DerivativeChainContinuation_Sixth12FourIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:18:05.250104+00:00
-- url     : https://prove2.me/theorems/b1ccd311-9ea5-40e8-a629-a62c638d5eef
-- title:
--   Sixth12Four Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Four_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12FourQ t *
--         DerivativeChainContinuation.sixth12G t (DerivativeChainContinuation.sixth12FourP t) =
--       -DerivativeChainContinuation.sixth12FourC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12FourQ t *
--         (DerivativeChainContinuation.sixth12G1 t +
--               2 * DerivativeChainContinuation.sixth12G2 t * DerivativeChainContinuation.sixth12FourP t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12FourP t ^ 2 +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12FourP t ^ 3) =
--       1 - DerivativeChainContinuation.sixth12FourC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12FourQ t *
--         (DerivativeChainContinuation.sixth12G2 t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12FourP t +
--           6 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12FourP t ^ 2) =
--       -DerivativeChainContinuation.sixth12FourC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12FourQ t *
--         (DerivativeChainContinuation.sixth12G3 t +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12FourP t) =
--       -DerivativeChainContinuation.sixth12FourC3 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Four_identity_4 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12FourQ t * DerivativeChainContinuation.sixth12G4 t =
--       -DerivativeChainContinuation.sixth12FourC4 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 14-18, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 20-24, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 26-30, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 32-36, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12FourIdentities.lean, lines 8-12, SHA-256 9bf08b5d51d607d69a46413e17bfe51c66b6a214763e6e4c5df645878b1c1cd0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_00.hex_ee.Def_DerivativeChainContinuation_Sixth12FourIdentitiesPart0
import Definitions.hex_01.hex_9a.Def_DerivativeChainContinuation_Sixth12FourIdentitiesPart1
import Definitions.hex_c3.hex_24.Def_DerivativeChainContinuation_Sixth12FourIdentitiesPart2
import Definitions.hex_4f.hex_b7.Def_DerivativeChainContinuation_Sixth12FourIdentitiesPart3
import Mathlib
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Four_identity_4 (t : ℂ) : sixth12FourQ t*sixth12G4 t=-sixth12FourC4 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12FourP,sixth12FourPCoeffs,sixth12FourQ,sixth12FourQCoeffs,sixth12FourC4,sixth12FourC4Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


