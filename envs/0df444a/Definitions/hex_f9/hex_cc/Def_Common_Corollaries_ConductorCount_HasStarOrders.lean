-- Prove2me | Definitions.hex_f9.hex_cc.Def_Common_Corollaries_ConductorCount_HasStarOrders
-- name    : Common_Corollaries_ConductorCount_HasStarOrders
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:04.320229+00:00
-- url     : https://prove2.me/theorems/f9ccdda2-ce26-58a1-9fd7-3273ad01fc0d
-- title:
--   Starred coefficient orders
-- statement:
--   A predicate on a curve over $\mathbb{Z}_p$ and $n$: prescribed divisibility orders of the coefficients hold and $p^2$ does not divide $a_2$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:169 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_66.hex_89.Def_Common_Corollaries_ConductorCount_HasCoefficientOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂


