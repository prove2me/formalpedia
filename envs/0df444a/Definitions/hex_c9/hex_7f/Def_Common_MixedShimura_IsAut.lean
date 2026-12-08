-- Prove2me | Definitions.hex_c9.hex_7f.Def_Common_MixedShimura_IsAut
-- name    : Common_MixedShimura_IsAut
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:09.113971+00:00
-- url     : https://prove2.me/theorems/c97f4ab8-1a32-5105-9545-e82817a34d23
-- title:
--   Automorphism of a mixed domain
-- statement:
--   A predicate saying a real matrix is invertible, intertwines the adjoint, fixes the weight-2 part, and preserves the Hermitian domain.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:207 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ee.hex_67.Def_Common_MixedShimura_hermitianDomain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}
variable (D : Datum n)
variable (μ₀ : Fin n → ℂ)

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀


