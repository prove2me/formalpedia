-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.mem_underPl_pullPl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:04.46699+00:00
-- url     : https://prove2.me/submissions/236857eb-0a99-43cb-9d10-7630e2a234cf

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] (F : Subfield E) [NumberField F]
variable {F} (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (σ : E ≃ₐ[ℚ] E) (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 F) :
    x ∈ (underPl F (pullPl σ w)).asIdeal ↔ w.valuation E (σ (algebraMap F E (x : F))) < 1 := by
  rw [mem_underPl, mem_pullPl, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := E)]
  rfl
end Formalism.MainNotions.Gaps.LevGap
