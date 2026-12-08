-- Prove2me | Definitions.hex_58.hex_bb.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_finiteNorm_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_finiteNorm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:17.686925+00:00
-- url     : https://prove2.me/theorems/58bbc5d7-dc5d-5965-a7c5-033bb314dc95
-- title:
--   Sup norm at a finite place
-- statement:
--   The maximum over coordinates of the absolute value of a vector at a finite place.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:22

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

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)


