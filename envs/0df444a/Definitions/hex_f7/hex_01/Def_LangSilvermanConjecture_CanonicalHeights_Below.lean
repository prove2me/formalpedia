-- Prove2me | Definitions.hex_f7.hex_01.Def_LangSilvermanConjecture_CanonicalHeights_Below
-- name    : LangSilvermanConjecture_CanonicalHeights_Below
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:31.555476+00:00
-- url     : https://prove2.me/theorems/f701295e-c75e-5f01-8104-5fa382b96a64
-- title:
--   Invariants below a bound
-- statement:
--   A predicate on an abelian variety and a real $H$: $H \ge 1$, the places of bad reduction have bounded total log norm, and for every regular top form the multiplier degrees and Faltings height are bounded in terms of $H$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:335

import Mathlib
import Definitions.hex_42.hex_67.Def_Common_Arithmetic_AbelianHeights_Neron_Eventually
import Definitions.hex_12.hex_d8.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
import Definitions.hex_08.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
import Definitions.hex_af.hex_10.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
import Definitions.hex_0d.hex_fe.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
import Definitions.hex_dd.hex_5b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers
import Definitions.hex_a6.hex_4e.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Semistable_IsSemistable
import Definitions.hex_c9.hex_8e.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_Regular
import Definitions.hex_e8.hex_8a.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}
variable [NumberField K] (c : Embedding A m)

def Below (A : AbelianVariety K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular →
    (Common.Arithmetic.AbelianHeights.Neron.Eventually K A.functionField fun L' K' _ _ _ _ _ => DegreeBelow ω (smoothMultipliers L' (𝓞 L') (ω.formIn L' K')) H) ∧
    ω.relFaltingsHeight ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : SmoothModel A (𝓞 K), Semistable.IsSemistable 𝒩 ∨ IsProper 𝒩.hom →
      DegreeBelow ω (𝒩.multipliers (ω.formIn K A.functionField)) H


