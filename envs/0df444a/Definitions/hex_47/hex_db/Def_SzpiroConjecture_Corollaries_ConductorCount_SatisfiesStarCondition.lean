-- Prove2me | Definitions.hex_47.hex_db.Def_SzpiroConjecture_Corollaries_ConductorCount_SatisfiesStarCondition
-- name    : SzpiroConjecture_Corollaries_ConductorCount_SatisfiesStarCondition
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:58.146497+00:00
-- url     : https://prove2.me/theorems/47db8f2f-f9e2-53c5-a84f-217ebeaa56e8
-- title:
--   Star condition
-- statement:
--   A predicate on a curve over $\mathbb{Z}_p$ and $n$: a non-divisibility condition on $b_6$ when $n$ is odd, or on $a_4^2-4a_2a_6$ when $n$ is even.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:131

import Mathlib
import Definitions.hex_28.hex_db.Def_SzpiroConjecture_Corollaries_ConductorCount_cubicDisc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆


