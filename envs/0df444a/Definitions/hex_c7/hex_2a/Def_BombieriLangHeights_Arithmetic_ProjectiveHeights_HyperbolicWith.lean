-- Prove2me | Definitions.hex_c7.hex_2a.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_HyperbolicWith
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_HyperbolicWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:17.56903+00:00
-- url     : https://prove2.me/theorems/c72ad50b-3766-5517-aaae-66149fb08d28
-- title:
--   Hyperbolic height bound, parametrized by G
-- statement:
--   A Prop parametrized by $G$: for algebraic points in the zero set of a family of forms, either there is no entire curve or a hyperbolicity condition holds modulo a hypersurface, then the height is bounded by a $G$-bound in degree and discriminant.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:325

import Mathlib
import Definitions.hex_c0.hex_24.Def_BombieriLangHeights_Arithmetic_Brody_IsForm
import Definitions.hex_7c.hex_25.Def_BombieriLangHeights_Arithmetic_Hyperbolic_HyperbolicModulo
import Definitions.hex_c4.hex_09.Def_BombieriLangHeights_Arithmetic_Hyperbolic_NoEntireCurve
import Definitions.hex_9c.hex_a2.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_zerosAt
import Definitions.hex_56.hex_1e.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Exceptional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height Hyperbolic Brody
variable (G : ℕ → ℕ)

def HyperbolicWith : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, IsForm g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional g ![θ] →
    ∀ y ∈ zerosAt θ E, (NoEntireCurve (zerosAt (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      IsForm s a h ∧ value θ y h ≠ 0 ∧ HyperbolicModulo (zerosAt (σ θ) E) {x | value (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


