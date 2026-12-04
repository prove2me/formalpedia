-- Prove2me | solution 1 for GroundTheory.ProfCoh.isComplex_infPlaceOfEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:30.095567+00:00
-- url     : https://prove2.me/submissions/c7b5e8b5-17fa-4d2f-9d07-114195bd89cc

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange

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
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
omit [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {r : F.1} (hr : r ^ 2 = -1) :
    (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).IsComplex := by
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  intro hreal
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hreal
  have h : e (algebraMap F.1 _ r) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hr, map_neg, map_one, map_neg, map_one]
  have := sq_nonneg (e (algebraMap F.1 _ r))
  rw [h] at this
  linarith
end GroundTheory.ProfCoh
