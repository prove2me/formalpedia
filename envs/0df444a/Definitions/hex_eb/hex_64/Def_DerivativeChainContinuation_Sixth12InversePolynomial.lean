-- Prove2me | Definitions.hex_eb.hex_64.Def_DerivativeChainContinuation_Sixth12InversePolynomial
-- name    : DerivativeChainContinuation_Sixth12InversePolynomial
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:40.689882+00:00
-- url     : https://prove2.me/theorems/eb644090-c929-47d8-b77e-b9e4ad30f138
-- title:
--   Sixth12Inverse Polynomial definitions
-- statement:
--   The exact parameterized polynomial for the inverse-root problem at derivative row 12 of a normalized cubic sixth power.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12G : ℂ → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12G0 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12G1 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12G2 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12G3 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12G4 : ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 4-4, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 5-5, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 6-6, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 7-7, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 8-8, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12InversePolynomial.lean, lines 9-10, SHA-256 209298aadd904a9eb048eb0539de06accfccc9a0e19f16fce2d0256c183d1ed0. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth12G0 (t : ℂ) : ℂ := 18564-48048*t+45045*t^2-18480*t^3+3150*t^4-168*t^5+t^6
noncomputable def sixth12G1 (t : ℂ) : ℂ := -30030+51480*t-27720*t^2+5040*t^3-210*t^4
noncomputable def sixth12G2 (t : ℂ) : ℂ := 13860-12600*t+2520*t^2-60*t^3
noncomputable def sixth12G3 (t : ℂ) : ℂ := -1680+420*t
noncomputable def sixth12G4 (_t : ℂ) : ℂ := 15
noncomputable def sixth12G (t w : ℂ) : ℂ :=
  sixth12G0 t+sixth12G1 t*w+sixth12G2 t*w^2+sixth12G3 t*w^3+sixth12G4 t*w^4
end DerivativeChainContinuation


