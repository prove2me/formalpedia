-- Prove2me | Definitions.hex_4b.hex_8d.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_relativeLogHeight_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_relativeLogHeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:31.784433+00:00
-- url     : https://prove2.me/theorems/4b8ddfaa-e413-51f4-b39f-54265e0c12e7
-- title:
--   Relative height of a vector
-- statement:
--   The product of the sup norms over all infinite places (with multiplicity) and over all finite places.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:24

import Mathlib
import Definitions.hex_58.hex_bb.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_finiteNorm_v2
import Definitions.hex_65.hex_d0.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_infiniteNorm_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x


