-- Prove2me | solution 1 for GroundTheory.Global.isConj_conjAt_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:49:20.405703+00:00
-- url     : https://prove2.me/submissions/34911f46-24e6-4391-8472-12b6a39c8262

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Theorems.hex_0a.hex_33.Thm_GroundTheory_Global_conjAt_of_isReal
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt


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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
omit [NumberField K] [NumberField L]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] {w : InfinitePlace L}
    (hv : (w.comap (algebraMap K L)).IsReal) : IsConj w.embedding (conjAt K w) := by
  by_cases hw : w.IsReal
  · rw [conjAt_of_isReal hw]
    exact isConj_one_iff.2 (isReal_iff.1 hw)
  · exact isConj_conjAt (isRamified_iff.2 ⟨not_isReal_iff_isComplex.1 hw, hv⟩)
end GroundTheory.Global
