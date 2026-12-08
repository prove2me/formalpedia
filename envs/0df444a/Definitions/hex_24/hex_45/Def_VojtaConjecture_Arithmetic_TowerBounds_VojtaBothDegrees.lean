-- Prove2me | Definitions.hex_24.hex_45.Def_VojtaConjecture_Arithmetic_TowerBounds_VojtaBothDegrees
-- name    : VojtaConjecture_Arithmetic_TowerBounds_VojtaBothDegrees
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:31.709861+00:00
-- url     : https://prove2.me/theorems/24450602-9f04-56b2-999c-5efd24e55657
-- title:
--   Vojta statement controlling both degrees
-- statement:
--   A statement asserting Vojta-type inequalities with a proper closed exceptional set for points of bounded degree, plus a uniform version with a degree-dependent bound, for varieties over number fields.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:347

import Mathlib
import Definitions.hex_11.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBig
import Definitions.hex_78.hex_50.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsCanonical
import Definitions.hex_ee.hex_5d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsNormalCrossings
import Definitions.hex_ab.hex_03.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsWeilFunction
import Definitions.hex_67.hex_0f.Def_VojtaConjecture_Arithmetic_TowerBounds_Inequality
import Definitions.hex_9e.hex_0f.Def_VojtaConjecture_Arithmetic_TowerBounds_logRoot
import Definitions.hex_fe.hex_df.Def_VojtaConjecture_Arithmetic_TowerBounds_weilTerm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.CompleteVarieties Variety

def VojtaBothDegrees : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
    ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
      K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
      Inequality lK lD lA S ε P (logRoot F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
    ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
      K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
      Inequality lK lD lA S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))


