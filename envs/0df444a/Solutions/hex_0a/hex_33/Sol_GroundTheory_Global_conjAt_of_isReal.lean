-- Prove2me | solution 1 for GroundTheory.Global.conjAt_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:35:04.53343+00:00
-- url     : https://prove2.me/submissions/7d447564-9949-40b2-b570-99c683f01d6f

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
theorem _root_.solution {w : InfinitePlace L} (hw : w.IsReal) : conjAt K w = 1 :=
  conjOfEmbedding_eq (isConj_one_iff.2 (isReal_iff.1 hw))
end GroundTheory.Global
