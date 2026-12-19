-- Prove2me | Definitions.hex_ca.hex_a7.Def_DerivativeChainContinuation_CertifiedOddPolynomial
-- name    : DerivativeChainContinuation_CertifiedOddPolynomial
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:18.466203+00:00
-- url     : https://prove2.me/theorems/caa7fb7e-0b20-4cc0-b4c8-07744a659f4f
-- title:
--   Certified Odd Polynomial definitions
-- statement:
--   For a finite real coefficient vector c, define the complex odd polynomial by the finite sum of c(i) times w to the power 2i+3. The empty coefficient vector gives zero.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.certifiedOddPolynomial : {n : ℕ} → (Fin n → ℝ) → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedOddPolynomial.lean, lines 7-8, SHA-256 30a122c19e2f636ebb527a5c9451f23d22d474775efa99aa8cf99b5b02beec25. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def certifiedOddPolynomial {n : ℕ} (c : Fin n → ℝ) (w : ℂ) : ℂ :=
  ∑ i,(c i:ℂ)*w^(2*i.val+3)








end DerivativeChainContinuation


