-- Prove2me | solution 1 for GroundTheory.ProfCoh.completionEmbedding_completionMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:49:40.777258+00:00
-- url     : https://prove2.me/submissions/666b4498-7bbe-4de9-9bb9-4e36285786a6

import Mathlib
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver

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
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
  {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : (placeOfEmbedding ι F).1.adicCompletion F.1) :
    completionEmbedding ι E (completionMap (placeOfEmbedding ι F).1 (placeOfEmbedding ι E).1 a) =
      completionEmbedding ι F a := by
  have : completionEmbeddingBelow ι F E (placeOfEmbedding ι F) = completionEmbedding ι F :=
    algHom_ext_adicCompletion F fun x ↦ by
      rw [completionEmbeddingBelow_algebraMap, completionEmbedding_algebraMap]
  exact DFunLike.congr_fun this a
end GroundTheory.ProfCoh
