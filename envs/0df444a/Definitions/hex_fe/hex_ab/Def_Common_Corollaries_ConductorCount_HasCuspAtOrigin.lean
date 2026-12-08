-- Prove2me | Definitions.hex_fe.hex_ab.Def_Common_Corollaries_ConductorCount_HasCuspAtOrigin
-- name    : Common_Corollaries_ConductorCount_HasCuspAtOrigin
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:21.298485+00:00
-- url     : https://prove2.me/theorems/feab64cf-beb0-554d-825e-3ad9f7cc6cf8
-- title:
--   Cusp at the origin
-- statement:
--   A predicate on a Weierstrass curve over $\mathbb{Z}_p$: $p$ divides $a_3$, $a_4$, $a_6$ and $b_2$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:162 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂


