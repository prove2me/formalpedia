-- Prove2me | solution 2 for GroundTheory.Global.conjAt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:36.33836+00:00
-- url     : https://prove2.me/submissions/7538aca7-5f79-47c0-8794-dfb9f2d8ee2e

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_ce.hex_f9.Thm_GroundTheory_Global_isConj_iff_of_mk_eq
import Theorems.hex_b2.hex_d7.Thm_GroundTheory_Global_isConj_comp_iff
import Theorems.hex_af.hex_1f.Thm_GroundTheory_Global_conjOfEmbedding_congr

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
theorem _root_.solution [IsMulCommutative (L ≃ₐ[K] L)] (τ : L ≃ₐ[K] L) (w : InfinitePlace L) :
    conjAt K (τ • w) = conjAt K w := by
  refine conjOfEmbedding_congr fun σ ↦ ?_
  have h : mk (τ • w).embedding = mk (w.embedding.comp (τ.symm : L →+* L)) := by
    rw [mk_embedding, ← smul_mk, mk_embedding]
  rw [isConj_iff_of_mk_eq h]
  exact isConj_comp_iff
end GroundTheory.Global
