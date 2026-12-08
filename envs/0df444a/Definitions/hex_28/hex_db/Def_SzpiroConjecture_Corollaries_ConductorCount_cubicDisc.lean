-- Prove2me | Definitions.hex_28.hex_db.Def_SzpiroConjecture_Corollaries_ConductorCount_cubicDisc
-- name    : SzpiroConjecture_Corollaries_ConductorCount_cubicDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:20.36449+00:00
-- url     : https://prove2.me/theorems/28dbef6f-da45-5114-8dca-dbcb4d39107c
-- title:
--   Discriminant of the cubic
-- statement:
--   The discriminant expression of a cubic built from $a_2,a_4,a_6$ of a Weierstrass curve over $\mathbb{Z}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:124

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2


