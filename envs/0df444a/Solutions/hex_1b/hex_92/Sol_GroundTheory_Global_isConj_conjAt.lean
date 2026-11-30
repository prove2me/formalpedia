-- Prove2me | solution 1 for GroundTheory.Global.isConj_conjAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:46.265433+00:00
-- url     : https://prove2.me/submissions/916a5a82-fdec-4616-a1b1-6b6c8a87e81c

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite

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
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] {w : InfinitePlace L} (hw : w.IsRamified K) :
    IsConj w.embedding (conjAt K w) := by
  obtain ⟨σ, hσ⟩ := exists_isConj_of_isRamified (k := K) (φ := w.embedding) (by rwa [mk_embedding])
  rw [conjAt, conjOfEmbedding_eq hσ]
  exact hσ
end GroundTheory.Global
