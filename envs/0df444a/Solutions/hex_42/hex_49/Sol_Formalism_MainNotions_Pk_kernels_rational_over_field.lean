-- Prove2me | solution 1 for Formalism.MainNotions.Pk.kernels_rational_over_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:43:19.626592+00:00
-- url     : https://prove2.me/submissions/492b0b59-d476-43d5-8e4e-80598a3dbb36

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_DIV_Ev_and
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_e0.hex_b0.Thm_Formalism_MainNotions_DIV_Ev_of_ge
import Theorems.hex_a3.hex_89.Thm_Formalism_MainNotions_J_kernels_rational_over_coefficients
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_05.hex_79.Thm_Formalism_MainNotions_Pk_kRatE_of
import Theorems.hex_cc.hex_30.Thm_Formalism_MainNotions_Pk_level_prime_items_large_scale
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution {crystallineComparison : ℝ} (hT : TuSize Fm) (hDl : J.DlSize Fm) (h10 : LevelPrimeItems Fm crystallineComparison) (hLL : LLKerE Fm) :
    DIV.Ev Fm fun x _ i => LocalQuadraticParts.KernelRationality (Fm.D x i) := by
  obtain ⟨x0, hk⟩ := kRatE_of hLL
  have k : DIV.Ev Fm fun x _ i => StandardLatticesGL3.kRat (Fm.D x i) := ⟨x0, fun x hx h1 i => hk x hx h1 i⟩
  exact ((DIV.Ev.of_ge (level_prime_items_large_scale Fm hT hDl h10)).and k).imp fun _ _ _ ⟨p, k⟩ => J.kernels_rational_over_coefficients _ k (fun u => (p u).2.2.1)
end Formalism.MainNotions.Pk
