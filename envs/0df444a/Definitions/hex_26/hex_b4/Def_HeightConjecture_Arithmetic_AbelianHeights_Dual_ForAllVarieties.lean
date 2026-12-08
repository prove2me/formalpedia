-- Prove2me | Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:55.838053+00:00
-- url     : https://prove2.me/theorems/26b4190c-94dd-503f-94eb-23fbd9468f3b
-- title:
--   Uniform statement over abelian varieties with a bound function
-- statement:
--   Takes a bound function $C$ and a property of an abelian variety, a regular top form model and a real number. It asserts the property for every abelian variety over a number field with good reduction outside a finite set of places and every regular model, at the height bound $(\dim A/2 + 1/(n+1))$ times a normalized log conductor and discriminant term plus $C$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:217

import Mathlib
import Definitions.hex_a8.hex_e3.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
import Definitions.hex_30.hex_9a.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
import Definitions.hex_df.hex_fc.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAlgebraFunctionField
import Definitions.hex_d1.hex_61.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
import Definitions.hex_8c.hex_29.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_Regular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def ForAllVarieties (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.HasGoodReductionAt w) →
    ∀ m : TopFormModel K A.functionField A.dim, m.Regular → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))


