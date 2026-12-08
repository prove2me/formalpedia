-- Prove2me | Definitions.hex_d3.hex_47.Def_EffectiveSubspace_Statement_v2
-- name    : EffectiveSubspace_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:28.893903+00:00
-- url     : https://prove2.me/theorems/d347a349-d3e9-58b6-9237-42d643ca0768
-- title:
--   Effective subspace statement
-- statement:
--   The effective subspace theorem in the hyperplane form with the explicit bound.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:72

import Mathlib
import Definitions.hex_01.hex_5f.Def_EffectiveSubspace_ExplicitBounds_SubspaceTheorem_exists_hyperplane_of_singleBound_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace

def Statement : Prop :=
  ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound


