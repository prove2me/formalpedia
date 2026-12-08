-- Prove2me | Definitions.hex_55.hex_dc.Def_Common_Corollaries_IsGloballyMinimal
-- name    : Common_Corollaries_IsGloballyMinimal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:22.182753+00:00
-- url     : https://prove2.me/theorems/55dc4fbe-0681-5f5e-a3f2-5c3be75af163
-- title:
--   Globally minimal Weierstrass equation
-- statement:
--   A predicate on an integral Weierstrass curve: its discriminant has minimal absolute value among integral models rational-isomorphic to it.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:39 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|


