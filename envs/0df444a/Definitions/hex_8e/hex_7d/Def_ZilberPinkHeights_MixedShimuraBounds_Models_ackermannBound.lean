-- Prove2me | Definitions.hex_8e.hex_7d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_ackermannBound
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_ackermannBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:30.561869+00:00
-- url     : https://prove2.me/theorems/8e7d0698-bc6e-5d2e-9f52-4c8e07cf77b4
-- title:
--   Ackermann bound for mixed case
-- statement:
--   A numeric bound defined as the Ackermann function at level 26 applied to $s+1$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:383

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)


