-- Prove2me | Definitions.hex_fb.hex_6b.Def_DerivativeChainContinuation_BoundedOddError
-- name    : DerivativeChainContinuation_BoundedOddError
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:34.549802+00:00
-- url     : https://prove2.me/theorems/fb6bddbb-1b7a-4135-a20f-328b984e61aa
-- title:
--   Bounded Odd Error definitions
-- statement:
--   For any complex function H, define its odd error transform by w times H(w squared). Bounds and regularity are separate assertions.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.oddHolomorphicError : (ℂ → ℂ) → ℂ → ℂ
--   ```
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/BoundedOddError.lean#L6-L6

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def oddHolomorphicError (H : ℂ → ℂ) (w : ℂ) : ℂ := w*H (w^2)










end DerivativeChainContinuation


