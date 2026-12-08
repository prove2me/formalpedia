-- Prove2me | Definitions.hex_ef.hex_db.Def_EffectiveFaltingsCosets_AbelianSetting_OffCutCosetsWith
-- name    : EffectiveFaltingsCosets_AbelianSetting_OffCutCosetsWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:19.281891+00:00
-- url     : https://prove2.me/theorems/efdb81dc-133c-57b8-8d2f-6f242d783866
-- title:
--   Off cut cosets statement
-- statement:
--   A Prop on bound functions $a$, $B$, $e$: for abelian varieties with charts, subsets and group laws, a bound on points outside cut out cosets holds.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:397

import Mathlib
import Definitions.hex_9a.hex_0e.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsCutOut
import Definitions.hex_4b.hex_08.Def_EffectiveFaltingsCosets_AbelianSetting_OffCosetsWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Common.AbelianSetting.Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Common.Corollaries.LogCotangent.Homogeneous σ →
    (∀ y : Fin (r + 1) → Common.AbelianSetting.Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Common.AbelianSetting.Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Common.AbelianSetting.Algebraic)), Infinite H ∧ c.IsCutOut (e g) H ∧
        c.IsCutOut (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, Common.Corollaries.LogCotangent.coeffHeight (σ i) + ∑ j, ∑ l, Common.Corollaries.LogCotangent.coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


