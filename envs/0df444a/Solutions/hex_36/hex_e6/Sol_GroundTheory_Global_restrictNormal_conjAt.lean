-- Prove2me | solution 1 for GroundTheory.Global.restrictNormal_conjAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:39.910101+00:00
-- url     : https://prove2.me/submissions/ddd20394-fc4b-497d-99e5-dcbfb496683d

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Theorems.hex_04.hex_0a.Thm_GroundTheory_Global_isConj_conjAt_of_isReal
import Theorems.hex_b3.hex_7c.Thm_GroundTheory_Global_isConj_iff_forall
import Theorems.hex_ce.hex_f9.Thm_GroundTheory_Global_isConj_iff_of_mk_eq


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
omit [NumberField K] [NumberField L] [NumberField M]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] [IsGalois K M] (w : InfinitePlace M)
    (hv : (w.comap (algebraMap K M)).IsReal) :
    (conjAt K w).restrictNormal L = conjAt K (w.comap (algebraMap L M)) := by
  have h := isConj_conjAt_of_isReal M hv
  have hr : IsConj (w.embedding.comp (algebraMap L M)) ((conjAt K w).restrictNormal L) := by
    rw [isConj_iff_forall]
    intro l
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgEquiv.restrictNormal_commutes]
    exact h.eq _
  have hmk : mk (w.embedding.comp (algebraMap L M)) = mk (w.comap (algebraMap L M)).embedding := by
    rw [mk_embedding, ← comap_mk, mk_embedding]
  exact (conjOfEmbedding_eq ((isConj_iff_of_mk_eq hmk _).1 hr)).symm
end GroundTheory.Global
