-- Prove2me | Definitions.hex_4a.hex_47.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_AllVarietiesOccurInFamilies
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Dual_AllVarietiesOccurInFamilies
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:28.366839+00:00
-- url     : https://prove2.me/theorems/4a477e7c-e3d1-545c-ab7d-f48061a34077
-- title:
--   Every abelian variety occurs in a family with a regular form
-- statement:
--   A statement that every abelian variety over a number field has good reduction outside a finite set of places and admits a regular top form model, with the regular models being exactly the nonzero field multiples of one of them.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:232

import Mathlib
import Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
import Definitions.hex_31.hex_5b.Def_HeightConjecture_Arithmetic_AbelianHeights_TopFormModel_formIn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron

def AllVarietiesOccurInFamilies : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt w) ∧
    ∃ m : TopFormModel K A.functionField A.dim, m.Regular ∧ ∀ m' : TopFormModel K A.functionField A.dim,
      m'.Regular ↔ ∃ a : K, m'.formIn K A.functionField = algebraMap K A.functionField a • m.formIn K A.functionField


