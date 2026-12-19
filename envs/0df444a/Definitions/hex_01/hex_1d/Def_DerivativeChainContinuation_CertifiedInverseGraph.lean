-- Prove2me | Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
-- name    : DerivativeChainContinuation_CertifiedInverseGraph
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:51:55.924526+00:00
-- url     : https://prove2.me/theorems/011df183-0104-42f5-88aa-60a9e73bbb23
-- title:
--   Certified Inverse Graph definitions
-- statement:
--   For a complex function W, define the real intercept Re(W(0)), the negative real derivative slope at zero, and the second divided-difference remainder of W minus a comparison function. Bounds and analyticity are asserted separately under explicit hypotheses.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.certifiedGraphAlpha : (ℂ → ℂ) → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.certifiedGraphSlope : (ℂ → ℂ) → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.certifiedGraphTail : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedInverseGraph.lean, lines 10-11, SHA-256 0efea49e3dab1a03fcf2cad9c496c4552c250065b5e8ed6ca411146e0d2e48d9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedInverseGraph.lean, lines 8-8, SHA-256 0efea49e3dab1a03fcf2cad9c496c4552c250065b5e8ed6ca411146e0d2e48d9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/CertifiedInverseGraph.lean, lines 9-9, SHA-256 0efea49e3dab1a03fcf2cad9c496c4552c250065b5e8ed6ca411146e0d2e48d9. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace DerivativeChainContinuation

noncomputable def certifiedGraphAlpha (W : ℂ → ℂ) : ℝ := (W 0).re
noncomputable def certifiedGraphSlope (W : ℂ → ℂ) : ℝ := -(deriv W 0).re
noncomputable def certifiedGraphTail (W P : ℂ → ℂ) : ℂ → ℂ :=
  secondHolomorphicRemainder (fun t => W t-P t)


end DerivativeChainContinuation


