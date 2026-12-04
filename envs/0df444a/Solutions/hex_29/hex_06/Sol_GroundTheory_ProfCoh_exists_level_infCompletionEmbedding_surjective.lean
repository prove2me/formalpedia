-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_infCompletionEmbedding_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:45.060576+00:00
-- url     : https://prove2.me/submissions/35997fd9-0bce-4bd1-bf40-527d821ed5ea

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Theorems.hex_d3.hex_da.Thm_GroundTheory_ProfCoh_infCompletionEmbedding_surjective
import Theorems.hex_b3.hex_45.Thm_GroundTheory_ProfCoh_exists_level_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField GroundTheory.Global FiniteSubfield
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    ∃ p₀ : GLevel K, ∀ p : GLevel K, p₀ ≤ p → Function.Surjective (infCompletionEmbedding ι p.1) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ̄) two_pos
  obtain ⟨p₀, hr₀⟩ := exists_level_mem (K := K) r
  refine ⟨p₀, fun p hp ↦ ?_⟩
  have hrp : r ∈ p.1.1 := (show p₀.1.1 ≤ p.1.1 from hp) hr₀
  exact infCompletionEmbedding_surjective ι p.1 (r := ⟨r, hrp⟩) (Subtype.ext hr)
end GroundTheory.ProfCoh
