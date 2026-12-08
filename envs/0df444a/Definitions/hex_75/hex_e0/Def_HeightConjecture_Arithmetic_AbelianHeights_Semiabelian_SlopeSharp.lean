-- Prove2me | Definitions.hex_75.hex_e0.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_SlopeSharp
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_SlopeSharp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:54.214663+00:00
-- url     : https://prove2.me/theorems/75e00a15-2d75-56c4-be83-ab02d89b6aa4
-- title:
--   Sharpness of the slope
-- statement:
--   A statement that for every number field, genus $g > 0$ and slope $a < g/2$ there are abelian varieties of dimension $g$ with good reduction outside a finite set and regular model whose stable height exceeds $a$ times the log conductor term plus a constant.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:294

import Mathlib
import Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
import Definitions.hex_87.hex_ad.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_stableHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Arithmetic.AbelianHeights.Dual Module
variable {k : Type} [Field k]
variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def SlopeSharp : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : TopFormModel K A.functionField A.dim), A.dim = g ∧ (∀ w ∉ S, A.HasGoodReductionAt w) ∧ m.Regular ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < stableHeight m


