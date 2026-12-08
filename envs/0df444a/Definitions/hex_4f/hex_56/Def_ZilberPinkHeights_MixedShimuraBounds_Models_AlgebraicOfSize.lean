-- Prove2me | Definitions.hex_4f.hex_56.Def_ZilberPinkHeights_MixedShimuraBounds_Models_AlgebraicOfSize
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_AlgebraicOfSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:58.627355+00:00
-- url     : https://prove2.me/theorems/4f56fa0d-7036-5b8f-90fe-99bcdbb7bcb0
-- title:
--   Algebraic number of bounded size
-- statement:
--   A predicate saying a complex number is a root of a nonzero integer polynomial of size at most $R$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:354

import Mathlib
import Definitions.hex_15.hex_9d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_SizeAtMost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial

def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => η) P = 0


