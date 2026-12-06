-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_norm_tensor_eq_infiniteLocalNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:26.03988+00:00
-- url     : https://prove2.me/submissions/9eb5253b-88f5-4bb4-a2ce-ba46431083e7

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_5e.hex_54.Thm_GroundTheory_Global_Algebra_norm_pi
import Theorems.hex_65.hex_40.Thm_GroundTheory_Global_IdeleNorm_coe_infiniteLocalNorm
import Theorems.hex_06.hex_ad.Thm_GroundTheory_Global_SemiLocal_norm_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
open scoped Classical
namespace GroundTheory.Automorphic
theorem _root_.solution (v : InfinitePlace K)
    (y : (w : v.placesOver L) → ((w : InfinitePlace L).Completion)ˣ) :
    ∃ z : v.Completion ⊗[K] L,
      ((IdeleNorm.infiniteLocalNorm L v y : (v.Completion)ˣ) : v.Completion) =
        Algebra.norm v.Completion z := by
  refine ⟨(GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := L) v).symm
    (fun w ↦ (y w : (w : InfinitePlace L).Completion)), ?_⟩
  rw [← Algebra.norm_eq_of_algEquiv (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := L) v),
    AlgEquiv.apply_symm_apply, GroundTheory.Global.Algebra.norm_pi, IdeleNorm.coe_infiniteLocalNorm]
end GroundTheory.Automorphic
