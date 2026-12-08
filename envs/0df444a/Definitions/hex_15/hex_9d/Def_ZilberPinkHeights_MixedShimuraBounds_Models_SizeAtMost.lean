-- Prove2me | Definitions.hex_15.hex_9d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_SizeAtMost
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_SizeAtMost
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:16.573482+00:00
-- url     : https://prove2.me/theorems/159d0bb8-f7f9-5c9f-a9d1-e0944dd37c31
-- title:
--   Polynomial of bounded size, mixed case
-- statement:
--   A predicate saying a polynomial over the integers has total degree and all coefficients at most $R$ in absolute value.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:352

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R


