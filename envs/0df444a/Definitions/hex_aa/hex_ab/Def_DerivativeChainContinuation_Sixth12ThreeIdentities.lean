-- Prove2me | Definitions.hex_aa.hex_ab.Def_DerivativeChainContinuation_Sixth12ThreeIdentities
-- name    : DerivativeChainContinuation_Sixth12ThreeIdentities
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:48:10.376816+00:00
-- url     : https://prove2.me/theorems/aaab7947-64b7-49ed-ba7e-53cbe0668eab
-- title:
--   Sixth12Three Identities supporting facts
-- statement:
--   Exact polynomial identities for the specified normalized sixth-power inverse branch. These proved identities are used inside the branch-function definitions; the coefficient data remain exact.
--
--   Formalization Note. The precise statement types retained inside the bundle are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12Three_identity_0 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12ThreeQ t *
--         DerivativeChainContinuation.sixth12G t (DerivativeChainContinuation.sixth12ThreeP t) =
--       -DerivativeChainContinuation.sixth12ThreeC0 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_identity_1 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12ThreeQ t *
--         (DerivativeChainContinuation.sixth12G1 t +
--               2 * DerivativeChainContinuation.sixth12G2 t * DerivativeChainContinuation.sixth12ThreeP t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12ThreeP t ^ 2 +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12ThreeP t ^ 3) =
--       1 - DerivativeChainContinuation.sixth12ThreeC1 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_identity_2 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12ThreeQ t *
--         (DerivativeChainContinuation.sixth12G2 t +
--             3 * DerivativeChainContinuation.sixth12G3 t * DerivativeChainContinuation.sixth12ThreeP t +
--           6 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12ThreeP t ^ 2) =
--       -DerivativeChainContinuation.sixth12ThreeC2 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_identity_3 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12ThreeQ t *
--         (DerivativeChainContinuation.sixth12G3 t +
--           4 * DerivativeChainContinuation.sixth12G4 t * DerivativeChainContinuation.sixth12ThreeP t) =
--       -DerivativeChainContinuation.sixth12ThreeC3 t
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12Three_identity_4 : ∀ (t : ℂ),
--     DerivativeChainContinuation.sixth12ThreeQ t * DerivativeChainContinuation.sixth12G4 t =
--       -DerivativeChainContinuation.sixth12ThreeC4 t
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 14-18, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 20-24, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 26-30, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 32-36, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12ThreeIdentities.lean, lines 8-12, SHA-256 2ce15b310a35d7bd75ec8e6bdbb308047ac288e05887fecf7c98cfc16950be50. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Definitions.hex_f5.hex_e6.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart0
import Definitions.hex_fb.hex_56.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart1
import Definitions.hex_13.hex_bd.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart2
import Definitions.hex_9c.hex_61.Def_DerivativeChainContinuation_Sixth12ThreeIdentitiesPart3
import Mathlib
import Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation

theorem sixth12Three_identity_4 (t : ℂ) : sixth12ThreeQ t*sixth12G4 t=-sixth12ThreeC4 t := by
  norm_num (config := {maxSteps := 1000000}) [sixth12ThreeP,sixth12ThreePCoeffs,sixth12ThreeQ,sixth12ThreeQCoeffs,sixth12ThreeC4,sixth12ThreeC4Coeffs,
    sixth12G,sixth12G0,sixth12G1,sixth12G2,sixth12G3,sixth12G4,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


