-- Prove2me | Definitions.hex_91.hex_8a.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Siegel
-- name    : EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Siegel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:14.537424+00:00
-- url     : https://prove2.me/theorems/918a7143-fc71-5259-90a7-2f090bb7e919
-- title:
--   Effective Siegel height bound, all degrees
-- statement:
--   A statement bounding the height of $S$-integral points on plane curves of positive type over number fields. The bound depends on degree, coefficient height, $S$ and a field term.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:107

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_c5.hex_c0.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_fieldTerm_v2
import Definitions.hex_74.hex_9b.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_Typeu0027

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField MvPolynomial Module IsDedekindDomain

def Siegel : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Common.Arithmetic.PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → Type' (map i G) g n → 2 < 2 * g + n →
    (∀ m, Common.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      Common.AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm K)


