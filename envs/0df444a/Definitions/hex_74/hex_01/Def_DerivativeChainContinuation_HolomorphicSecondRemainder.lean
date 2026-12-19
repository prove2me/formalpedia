-- Prove2me | Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
-- name    : DerivativeChainContinuation_HolomorphicSecondRemainder
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:23.459784+00:00
-- url     : https://prove2.me/theorems/740148e7-2b21-43ca-8d3a-2203b01d19d1
-- title:
--   Holomorphic Second Remainder definitions
-- statement:
--   Define the second iterated divided difference of a complex function at the origin. Analytic and remainder-bound properties require the hypotheses of the later theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.secondHolomorphicRemainder : (ℂ → ℂ) → ℂ → ℂ
--   ```
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/HolomorphicSecondRemainder.lean#L7-L7

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology Set
namespace DerivativeChainContinuation

noncomputable def secondHolomorphicRemainder (f : ℂ → ℂ) (t : ℂ) : ℂ := dslope (dslope f 0) 0 t




end DerivativeChainContinuation


