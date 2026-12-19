-- Prove2me | Definitions.hex_79.hex_e1.Def_DerivativeChainContinuation_Sixth12OneIdentities
-- name    : DerivativeChainContinuation_Sixth12OneIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:14:22.506107+00:00
-- url     : https://prove2.me/theorems/79e1ad03-11ca-4a05-bc0e-3e4c7d49417d
-- title:
--   Sixth12One Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12One_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12OneQ t *
--         DerivativeChainContinuation.sixth12G t (DerivativeChainContinuation.sixth12OneP t) =
--       -DerivativeChainContinuation.sixth12OneC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12OneQ t *
--         (DerivativeChainContinuation.sixth12G1 t +
--               2 * DerivativeChainContinuation.sixth12G2 t * DerivativeChainContinuation.sixth12OneP t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12OneP t ^ 2 +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12OneP t ^ 3) =
--       1 - DerivativeChainContinuation.sixth12OneC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12OneQ t *
--         (DerivativeChainContinuation.sixth12G2 t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12OneP t +
--           6 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12OneP t ^ 2) =
--       -DerivativeChainContinuation.sixth12OneC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12OneQ t *
--         (DerivativeChainContinuation.sixth12G3 t +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12OneP t) =
--       -DerivativeChainContinuation.sixth12OneC3 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12One_identity_4 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12OneQ t * DerivativeChainContinuation.sixth12G4 t =
--       -DerivativeChainContinuation.sixth12OneC4 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 14-18, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 20-24, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 26-30, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 32-36, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12OneIdentities.lean, lines 8-12, SHA-256 d3a4f5ba365c1975f65af5ebe08c00bfd13b1e97a0f3dc570894e1be18a89358. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_b6.hex_63.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart0
import Definitions.hex_62.hex_5e.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart1
import Definitions.hex_28.hex_dc.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart2
import Definitions.hex_fe.hex_01.Def_DerivativeChainContinuation_Sixth12OneIdentitiesPart3
import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12One_identity_4 (t : ℂ) : sixth12OneQ t*sixth12G4 t=-sixth12OneC4 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12OneP,sixth12OnePCoeffs,sixth12OneQ,sixth12OneQCoeffs,sixth12OneC4,sixth12OneC4Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


