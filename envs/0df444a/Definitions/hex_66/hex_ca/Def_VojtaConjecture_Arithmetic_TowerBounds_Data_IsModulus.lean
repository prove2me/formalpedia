-- Prove2me | Definitions.hex_66.hex_ca.Def_VojtaConjecture_Arithmetic_TowerBounds_Data_IsModulus
-- name    : VojtaConjecture_Arithmetic_TowerBounds_Data_IsModulus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:32.006484+00:00
-- url     : https://prove2.me/theorems/66cacc8e-622e-587b-9bf3-a47ee9ed96f6
-- title:
--   Modulus condition for the data
-- statement:
--   A predicate saying the three local height systems have moduli bounded by $N$ for the data, and for $\varepsilon>1$ the ample height is bounded below off the exceptional set.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:316

import Mathlib
import Definitions.hex_7b.hex_d5.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_height
import Definitions.hex_46.hex_96.Def_VojtaConjecture_Arithmetic_CompleteVarieties_factorial
import Definitions.hex_6a.hex_75.Def_VojtaConjecture_Arithmetic_TowerBounds_Data_exceptional
import Definitions.hex_ed.hex_3c.Def_VojtaConjecture_Arithmetic_TowerBounds_HasModulus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety
section
variable {k : Type} [Field k] [NumberField k] {V : Variety k}
variable {K D A : V.Divisor} {g : ℕ}

def Data.IsModulus (Δ : Data K D A g) (e : ℕ) (ε : ℝ) (lK lD lA : V.LocalHeight) (N : ℕ+) : Prop :=
  HasModulus Δ.atlas K Δ.κ lK (factorial e) N ∧ HasModulus Δ.atlas D Δ.h lD (factorial e) N ∧
    HasModulus Δ.atlas A Δ.a lA (factorial e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Δ.exceptional e →
      -Real.log (N : ℕ) ≤ lA.height P / finrank ℚ k)


