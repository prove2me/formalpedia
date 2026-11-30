-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.TwistData.mapDomain_pullE
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T04:45:13.997847+00:00
-- url     : https://prove2.me/submissions/a4cd8957-dc1a-49b2-beea-b2164033d36a

import Definitions.hex_4e.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutionXFirstEmbedding
import Definitions.hex_ca.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MonomialMemPolKSg
import Theorems.hex_31.hex_25.Thm_Formalism_MainNotions_PlaneGram_TwistData_pullE_apply
import Theorems.hex_84.hex_87.Thm_Formalism_MainNotions_PlaneGram_eIn_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K) (j : Fin D.J)
namespace Formalism.MainNotions.PlaneGram.TwistData
theorem _root_.solution (ζ : D.EM) :
    Finsupp.mapDomain (Prod.map (D.e0 j) id) (D.pullE j ζ) = eIn (D.outSeg j) ζ := by
  ext ⟨i, a⟩
  by_cases hi : ∃ k, D.e0 j k = i
  · obtain ⟨k, rfl⟩ := hi
    have hinj : Function.Injective (Prod.map (D.e0 j) (id : Fin D.r → Fin D.r)) :=
      (D.index_embedding_injective j).prodMap Function.injective_id
    have hout : ¬ D.outSeg j (D.e0 j k) := fun h => h ⟨k, rfl⟩
    exact (Finsupp.mapDomain_apply hinj (D.pullE j ζ) (k, a)).trans
      ((D.pullE_apply j ζ k a).trans ((eIn_apply (out := D.outSeg j) ζ (D.e0 j k, a)).trans (if_neg hout)).symm)
  · have hout : D.outSeg j i := hi
    rw [Finsupp.mapDomain_notin_range]
    · exact ((eIn_apply (out := D.outSeg j) ζ (i, a)).trans (if_pos hout)).symm
    · rintro ⟨⟨k, b⟩, hkb⟩
      exact hi ⟨k, (Prod.mk.inj hkb).1⟩
end Formalism.MainNotions.PlaneGram.TwistData
