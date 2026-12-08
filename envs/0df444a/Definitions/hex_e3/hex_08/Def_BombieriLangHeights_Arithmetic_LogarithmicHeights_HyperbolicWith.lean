-- Prove2me | Definitions.hex_e3.hex_08.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_HyperbolicWith
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_HyperbolicWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:32.346506+00:00
-- url     : https://prove2.me/theorems/e308bd69-b1de-5ad5-983a-ac71ae86e67a
-- title:
--   Logarithmic hyperbolic height bound, parametrized by G
-- statement:
--   A Prop parametrized by $G$ asserting a hyperbolicity statement for the cone cut out by forms, modulo a hypersurface, for exceptional algebraic integers.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:365

import Mathlib
import Definitions.hex_c0.hex_24.Def_BombieriLangHeights_Arithmetic_Brody_IsForm
import Definitions.hex_c3.hex_3f.Def_BombieriLangHeights_Arithmetic_Brody_boundary
import Definitions.hex_00.hex_0e.Def_BombieriLangHeights_Arithmetic_Brody_cone
import Definitions.hex_7c.hex_25.Def_BombieriLangHeights_Arithmetic_Hyperbolic_HyperbolicModulo
import Definitions.hex_56.hex_1e.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Exceptional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height Hyperbolic Brody
variable (G : ℕ → ℕ)

def HyperbolicWith : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm g (a i) (E i)) → (∀ j, IsForm g e (B j)) → IsForm t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional g ![(θ : F)] →
    HyperbolicModulo (cone (σ θ) E B) {x | value (σ θ) x h = 0} → ∀ y ∈ cone (θ : F) E B, value (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


