-- Prove2me | Definitions.hex_69.hex_70.Def_BombieriLangHeights_Arithmetic_SearchHeights_HyperbolicAlgorithm
-- name    : BombieriLangHeights_Arithmetic_SearchHeights_HyperbolicAlgorithm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:49.671798+00:00
-- url     : https://prove2.me/theorems/6970aea7-5b5f-590b-89b6-976e79384a0a
-- title:
--   Hyperbolic algorithm exists
-- statement:
--   States that there is a partial recursive function that, given a description of an algebraic number and two families of search procedures, with a hyperbolicity hypothesis, outputs a finite list of candidates meeting a stated height property.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:402

import Mathlib
import Definitions.hex_7c.hex_25.Def_BombieriLangHeights_Arithmetic_Hyperbolic_HyperbolicModulo
import Definitions.hex_1d.hex_92.Def_BombieriLangHeights_Arithmetic_SearchHeights_zerosOf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.SearchHeights
open NumberField Module Height VojtaInequality.SchemeSetting

def HyperbolicAlgorithm : Prop := ∃ f : (ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : SearchProcedure) (G H : List SearchProcedure) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G) →
    (∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H) →
    Hyperbolic.HyperbolicModulo (zerosOf θ N G \ {0}) (zerosOf θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ zerosOf t N G \ zerosOf t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)


