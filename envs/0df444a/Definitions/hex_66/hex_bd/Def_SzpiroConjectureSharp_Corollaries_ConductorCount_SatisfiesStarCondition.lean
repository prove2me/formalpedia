-- Prove2me | Definitions.hex_66.hex_bd.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_SatisfiesStarCondition
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_SatisfiesStarCondition
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:02.067418+00:00
-- url     : https://prove2.me/theorems/66bd1ef0-2a17-5847-8ab3-9c954ad50cd6
-- title:
--   Star condition (sharp version)
-- statement:
--   A predicate on a curve over $\mathbb{Z}_p$ and $n$: a non-divisibility condition on $b_6$ when $n$ is odd, or on $a_4^2-4a_2a_6$ when $n$ is even.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:172

import Mathlib
import Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆


