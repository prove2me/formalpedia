-- Prove2me | Definitions.hex_5d.hex_36.Def_VojtaConjecture_Arithmetic_TowerBounds_VojtaExplicitWith
-- name    : VojtaConjecture_Arithmetic_TowerBounds_VojtaExplicitWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:37.214635+00:00
-- url     : https://prove2.me/theorems/5d364942-6770-52f2-a611-e87ae12f5ddc
-- title:
--   Explicit Vojta statement for given bounds
-- statement:
--   A statement, parametrized by bound functions $G$ and $T$, asserting an effective Vojta inequality with explicit exceptional closed sets and moduli for canonical, normal-crossings and big divisors on varieties over number fields.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:334

import Mathlib
import Definitions.hex_11.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBig
import Definitions.hex_78.hex_50.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsCanonical
import Definitions.hex_ee.hex_5d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsNormalCrossings
import Definitions.hex_ab.hex_03.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsWeilFunction
import Definitions.hex_66.hex_ca.Def_VojtaConjecture_Arithmetic_TowerBounds_Data_IsModulus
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
open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety

def VojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig → (∃ g, Nonempty (Data K D A g)) ∧ ∀ (g : ℕ) (Δ : Data K D A g),
  (∀ e, IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ lK lD lA : V.LocalHeight,
    (K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ N, Δ.IsModulus (G g) ε lK lD lA N) ∧
  ∀ N, Δ.IsModulus (G g) ε lK lD lA N →
    ∀ (S : Finset (Place k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (B : ℕ),
      P.pt ∉ Δ.exceptional (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        Inequality lK lD lA S ε P (logRoot F + (B + weilTerm S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → Inequality lK lD lA S ε P
        (2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))


