-- Prove2me | Definitions.hex_ec.hex_00.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_cubicDisc
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_cubicDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:01.225991+00:00
-- url     : https://prove2.me/theorems/ec007e46-396d-59f6-8ab9-b40c70a3a819
-- title:
--   Discriminant of the cubic (sharp version)
-- statement:
--   The discriminant expression of a cubic built from $a_2,a_4,a_6$ of a Weierstrass curve over $\mathbb{Z}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:165

import Mathlib
import Definitions.hex_ff.hex_9c.Def_SzpiroConjectureSharp_Corollaries_twoCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2


