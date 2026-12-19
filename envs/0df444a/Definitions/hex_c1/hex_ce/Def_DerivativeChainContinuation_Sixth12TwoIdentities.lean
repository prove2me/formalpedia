-- Prove2me | Definitions.hex_c1.hex_ce.Def_DerivativeChainContinuation_Sixth12TwoIdentities
-- name    : DerivativeChainContinuation_Sixth12TwoIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:46:40.821434+00:00
-- url     : https://prove2.me/theorems/c1ce1ee4-a8a6-4241-897c-3c97ee0cb31c
-- title:
--   Sixth12Two Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Two_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12TwoQ t *
--         DerivativeChainContinuation.sixth12G t (DerivativeChainContinuation.sixth12TwoP t) =
--       -DerivativeChainContinuation.sixth12TwoC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12TwoQ t *
--         (DerivativeChainContinuation.sixth12G1 t +
--               2 * DerivativeChainContinuation.sixth12G2 t * DerivativeChainContinuation.sixth12TwoP t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12TwoP t ^ 2 +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12TwoP t ^ 3) =
--       1 - DerivativeChainContinuation.sixth12TwoC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12TwoQ t *
--         (DerivativeChainContinuation.sixth12G2 t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12TwoP t +
--           6 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12TwoP t ^ 2) =
--       -DerivativeChainContinuation.sixth12TwoC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12TwoQ t *
--         (DerivativeChainContinuation.sixth12G3 t +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12TwoP t) =
--       -DerivativeChainContinuation.sixth12TwoC3 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Two_identity_4 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12TwoQ t * DerivativeChainContinuation.sixth12G4 t =
--       -DerivativeChainContinuation.sixth12TwoC4 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 14-18, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 20-24, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 26-30, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 32-36, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12TwoIdentities.lean, lines 8-12, SHA-256 690790f68f2eee0d70a23d64c133df920c9d2029b857af8db39c9cd585e85a9e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_84.hex_16.Def_DerivativeChainContinuation_Sixth12TwoIdentitiesPart0
import Definitions.hex_f4.hex_1d.Def_DerivativeChainContinuation_Sixth12TwoIdentitiesPart1
import Definitions.hex_e4.hex_0a.Def_DerivativeChainContinuation_Sixth12TwoIdentitiesPart2
import Definitions.hex_0d.hex_bb.Def_DerivativeChainContinuation_Sixth12TwoIdentitiesPart3
import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Two_identity_4 (t : ℂ) : sixth12TwoQ t*sixth12G4 t=-sixth12TwoC4 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12TwoP,sixth12TwoPCoeffs,sixth12TwoQ,sixth12TwoQCoeffs,sixth12TwoC4,sixth12TwoC4Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


