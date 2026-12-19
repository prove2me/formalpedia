-- Prove2me | Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
-- name    : DerivativeChainContinuation_Sixth11InversePolynomial
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:30.544409+00:00
-- url     : https://prove2.me/theorems/5225d756-4f66-416a-b880-209206596536
-- title:
--   Sixth11Inverse Polynomial definitions
-- statement:
--   The exact parameterized polynomial for the inverse-root problem at derivative row 11 of a normalized cubic sixth power.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11G : ℂ → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11G0 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11G1 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11G2 : ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11G3 : ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11InversePolynomial.lean, lines 4-4, SHA-256 56d85219c72c356ac4a35eef07f04d187e82b98f4808caddbd9ac4476a3c8817. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11InversePolynomial.lean, lines 5-5, SHA-256 56d85219c72c356ac4a35eef07f04d187e82b98f4808caddbd9ac4476a3c8817. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11InversePolynomial.lean, lines 6-6, SHA-256 56d85219c72c356ac4a35eef07f04d187e82b98f4808caddbd9ac4476a3c8817. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11InversePolynomial.lean, lines 7-7, SHA-256 56d85219c72c356ac4a35eef07f04d187e82b98f4808caddbd9ac4476a3c8817. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11InversePolynomial.lean, lines 8-8, SHA-256 56d85219c72c356ac4a35eef07f04d187e82b98f4808caddbd9ac4476a3c8817. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth11G0 (t : ℂ) : ℂ := 5304-11440*t+8580*t^2-2640*t^3+300*t^4-8*t^5
noncomputable def sixth11G1 (t : ℂ) : ℂ := -6435+8580*t-3300*t^2+360*t^3-5*t^4
noncomputable def sixth11G2 (t : ℂ) : ℂ := 1980-1200*t+120*t^2
noncomputable def sixth11G3 (t : ℂ) : ℂ := -120+10*t
noncomputable def sixth11G (t w : ℂ) : ℂ := sixth11G0 t+sixth11G1 t*w+sixth11G2 t*w^2+sixth11G3 t*w^3
end DerivativeChainContinuation


