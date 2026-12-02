-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_infiniteLocalSymbol_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:41.999161+00:00
-- url     : https://prove2.me/submissions/00bf3c5a-63bc-45eb-b2af-6404c66d6791

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Global_completionConj_algebraMap
import Theorems.hex_fa.hex_ea.Thm_GroundTheory_Global_infiniteLocalSymbol_apply
import Theorems.hex_1e.hex_31.Thm_GroundTheory_Global_infiniteLocalSymbol_of_not_isReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : InfinitePlace K)
namespace GroundTheory.Global
theorem _root_.solution (w : v.placesOver L) (x : v.Completionˣ) (l : L) :
    algebraMap L (w : InfinitePlace L).Completion (infiniteLocalSymbol L v x l) =
      InfinitePlace.localSymbol v (w : InfinitePlace L) x
        (algebraMap L (w : InfinitePlace L).Completion l) := by
  by_cases hv : v.IsReal
  · rw [infiniteLocalSymbol_apply L v hv w, InfinitePlace.localSymbol_apply v _ hv]
    split_ifs
    · exact (completionConj_algebraMap (w : InfinitePlace L) hv l).symm
    · rfl
  · rw [infiniteLocalSymbol_of_not_isReal L v hv, InfinitePlace.localSymbol_of_not_isReal v _ hv]
    rfl
end GroundTheory.Global
