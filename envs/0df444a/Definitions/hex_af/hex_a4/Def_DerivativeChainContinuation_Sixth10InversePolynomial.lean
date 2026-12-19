-- Prove2me | Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
-- name    : DerivativeChainContinuation_Sixth10InversePolynomial
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:25.181226+00:00
-- url     : https://prove2.me/theorems/afa48d8b-e40d-4062-8c0b-c4f1a8ca2f37
-- title:
--   Sixth10Inverse Polynomial definitions
-- statement:
--   The exact parameterized polynomial for the inverse-root problem at derivative row 10 of a normalized cubic sixth power.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10G : ℂ → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10G0 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10G1 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10G2 : ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10InversePolynomial.lean, lines 4-4, SHA-256 3e3007553c77143211910d5c18cef1ffe25db209a78927afa6a479929ab6da8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10InversePolynomial.lean, lines 5-5, SHA-256 3e3007553c77143211910d5c18cef1ffe25db209a78927afa6a479929ab6da8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10InversePolynomial.lean, lines 6-6, SHA-256 3e3007553c77143211910d5c18cef1ffe25db209a78927afa6a479929ab6da8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10InversePolynomial.lean, lines 7-7, SHA-256 3e3007553c77143211910d5c18cef1ffe25db209a78927afa6a479929ab6da8e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth10G0 (t : ℂ) : ℂ := 14586-25740*t+15015*t^2-3300*t^3+225*t^4-2*t^5
noncomputable def sixth10G1 (t : ℂ) : ℂ := -12870+12870*t-3300*t^2+180*t^3
noncomputable def sixth10G2 (t : ℂ) : ℂ := 2475-900*t+30*t^2
noncomputable def sixth10G (t w : ℂ) : ℂ := sixth10G0 t+sixth10G1 t*w+sixth10G2 t*w^2-60*w^3
end DerivativeChainContinuation


