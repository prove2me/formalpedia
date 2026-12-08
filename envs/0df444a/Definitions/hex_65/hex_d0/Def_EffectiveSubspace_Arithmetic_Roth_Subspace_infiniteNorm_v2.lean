-- Prove2me | Definitions.hex_65.hex_d0.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_infiniteNorm_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_infiniteNorm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:21.501002+00:00
-- url     : https://prove2.me/theorems/65d0785a-d653-5017-9619-f92ea7597d8e
-- title:
--   Sup norm at an infinite place
-- statement:
--   The maximum over coordinates of the absolute value of a vector at an archimedean place.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:20

import Mathlib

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

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)


