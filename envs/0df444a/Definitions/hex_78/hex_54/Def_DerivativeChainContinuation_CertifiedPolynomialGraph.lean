-- Prove2me | Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
-- name    : DerivativeChainContinuation_CertifiedPolynomialGraph
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:52.260212+00:00
-- url     : https://prove2.me/theorems/78543ab7-0840-4678-aa03-57e6b421ccc8
-- title:
--   Certified Polynomial Graph definitions
-- statement:
--   Define finite complex polynomials from real coefficient vectors and the associated inverse-coordinate remainder used to represent an actual root graph. Division uses the total field inverse; estimates away from zero carry explicit domain hypotheses.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.certifiedPolynomialRemainder : {n : ℕ} → (Fin (n + 2) → ℝ) → (ℂ → ℂ) → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.realPowerPolynomial : {n : ℕ} → (Fin n → ℝ) → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedPolynomialGraph.lean, lines 28-31, SHA-256 43c4ad64a617ea35873bb15551680cf329a2d9229ef6e09b924e67544adda9f9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedPolynomialGraph.lean, lines 8-9, SHA-256 43c4ad64a617ea35873bb15551680cf329a2d9229ef6e09b924e67544adda9f9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def realPowerPolynomial {n : ℕ} (c : Fin n → ℝ) (t : ℂ) : ℂ :=
  ∑ i,(c i:ℂ)*t^i.val





noncomputable def certifiedPolynomialRemainder {n : ℕ} (c : Fin (n+2) → ℝ)
    (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  z⁻¹*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) (z⁻¹^2)+
    certifiedGraphTail W (realPowerPolynomial c) (z⁻¹^2))






end DerivativeChainContinuation


