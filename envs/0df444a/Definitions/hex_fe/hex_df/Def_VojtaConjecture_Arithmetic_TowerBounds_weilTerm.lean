-- Prove2me | Definitions.hex_fe.hex_df.Def_VojtaConjecture_Arithmetic_TowerBounds_weilTerm
-- name    : VojtaConjecture_Arithmetic_TowerBounds_weilTerm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:07.797486+00:00
-- url     : https://prove2.me/theorems/fedf9539-e031-58f5-bcf6-467c3be816a4
-- title:
--   Weil term in the error
-- statement:
--   An explicit error expression built from $\varepsilon$, $N$, and the log norms of a finite set of places.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:327

import Mathlib
import Definitions.hex_bc.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_logNorm
import Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.CompleteVarieties Variety
section
variable {k : Type} [Field k] [NumberField k] {V : Variety k}
variable {K D A : V.Divisor} {g : ℕ}

def weilTerm (S : Finset (Place k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)


