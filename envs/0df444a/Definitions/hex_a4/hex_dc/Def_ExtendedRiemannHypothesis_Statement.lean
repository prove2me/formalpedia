-- Prove2me | Definitions.hex_a4.hex_dc.Def_ExtendedRiemannHypothesis_Statement
-- name    : ExtendedRiemannHypothesis_Statement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T07:39:23.477505+00:00
-- url     : https://prove2.me/theorems/a4dc5459-ec0a-559d-8e2e-dbe8a2435354
-- title:
--   ExtendedRiemannHypothesis.Statement
-- statement:
--   The def declaration from statements_only/ExtendedRiemannHypothesis.lean used by the Extended Riemann Hypothesis formalization.
-- source:
--   http://alpo.ge/statements_only.tar.gz

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis


