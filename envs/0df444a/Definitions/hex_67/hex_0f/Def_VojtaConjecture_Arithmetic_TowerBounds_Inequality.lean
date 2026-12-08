-- Prove2me | Definitions.hex_67.hex_0f.Def_VojtaConjecture_Arithmetic_TowerBounds_Inequality
-- name    : VojtaConjecture_Arithmetic_TowerBounds_Inequality
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:24.965688+00:00
-- url     : https://prove2.me/theorems/670fb58e-a0a3-52ec-83b1-c6a96a4d8cd6
-- title:
--   Vojta inequality statement
-- statement:
--   The inequality relating canonical and boundary heights to the truncated counting height, an $\varepsilon$ multiple of the ample height, and an error term, for a point over a number field.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:322

import Mathlib
import Definitions.hex_85.hex_e1.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor
import Definitions.hex_7b.hex_d5.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_height
import Definitions.hex_b7.hex_a2.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_truncatedCount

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

def Inequality (lK lD lA : V.LocalHeight) (S : Finset (Place k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.Point F) (err : ℝ) : Prop :=
  lK.height P / finrank ℚ k + lD.height P / finrank ℚ k ≤
    lD.truncatedCount P S / finrank ℚ k + ε * (lA.height P / finrank ℚ k) + err


