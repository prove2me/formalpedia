-- Prove2me | Definitions.hex_e8.hex_64.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_LangVojtaGenerated
-- name    : BombieriLangConjecture_Arithmetic_Hyperbolic_Log_LangVojtaGenerated
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:51.16354+00:00
-- url     : https://prove2.me/theorems/e864bf91-920b-55fd-ad70-5ab5267a2512
-- title:
--   Lang Vojta conjecture for generated models
-- statement:
--   A finiteness statement: for varieties of logarithmic general type over finitely generated fields, integral and rational points lie in a proper closed subset.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:205

import Mathlib
import Definitions.hex_c8.hex_74.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogGeneralType
import Definitions.hex_8b.hex_16.Def_BombieriLangConjecture_Arithmetic_Special_IsPointOf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | Special.IsPointOf Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite


