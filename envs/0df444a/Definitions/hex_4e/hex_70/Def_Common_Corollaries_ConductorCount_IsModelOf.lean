-- Prove2me | Definitions.hex_4e.hex_70.Def_Common_Corollaries_ConductorCount_IsModelOf
-- name    : Common_Corollaries_ConductorCount_IsModelOf
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:23.551636+00:00
-- url     : https://prove2.me/theorems/4e708f83-2246-50dd-9fee-863914fec1c1
-- title:
--   Integral model of a local curve
-- statement:
--   A predicate saying a curve over $\mathbb{Z}_p$ becomes isomorphic over $\mathbb{Q}_p$ to a given curve over $\mathbb{Q}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:189 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]


