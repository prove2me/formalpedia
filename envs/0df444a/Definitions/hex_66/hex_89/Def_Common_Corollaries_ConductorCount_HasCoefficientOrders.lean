-- Prove2me | Definitions.hex_66.hex_89.Def_Common_Corollaries_ConductorCount_HasCoefficientOrders
-- name    : Common_Corollaries_ConductorCount_HasCoefficientOrders
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.55367+00:00
-- url     : https://prove2.me/theorems/6689c8d3-e00a-556c-ae77-66326d9d18e1
-- title:
--   Coefficient divisibility orders
-- statement:
--   A predicate on a Weierstrass curve over $\mathbb{Z}_p$: $p^{i_1},p^{i_2},p^{i_3},p^{i_4},p^{i_6}$ divide $a_1,a_2,a_3,a_4,a_6$ respectively.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:158 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆


